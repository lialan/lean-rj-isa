# SPDX-License-Identifier: MIT
"""ExecSpec vocabulary: statement parts, their C++ templates, and body shapes.

An ExecSpec record describes one generated body (`execute_impl` or `execute_modifier_impl`) as an
ordered list of *parts*. Every part kind has one rendering rule here (`render_part`), and the
extractor builds parts by parsing the body's statements (`parse_stmts`), so extraction and
rendering share these definitions. Part kinds (field `k`):

  guard          named guard idiom; `g` is its name (GUARDS), `v` its holes
  modifiers      the ALU modifier word: `decl` (its declaration prefix, e.g. `const uint64_t`) or
                 `op` (`|=`), and `terms`, each {"bit", "if"} for `(if ? bit : 0u)`,
                 {"bit", "times"} for `(times * bit)`, or {"lit"} for a literal
  flag_if        `if (if) { flags |= bit; }`  (a MODE-derived arithmetic flag)
  call           a call statement: `fn` (callee text), `targs` (template arguments), `args`
  decl           a local: `attr`, `type`, `name`, and `init` (`= e`), `ctor` (`(args)`),
                 `brace` (`{args}`), `array` (`[n]`) as present
  assign         `lhs op rhs;` (memory-descriptor fields and locals)
  if             `if (cond) {then} [else {else} | else if ...]`
  for            `for (init; cond; step) {body}` (the lane loops of memory bodies)
  return         `return [v];`      continue, break
  expr           any other expression statement `v;`
  raw            a statement outside the vocabulary, kept verbatim (`text`, `line`, `why`)

Call arguments are objects {"t", "v"} (plus "name" from a `/*name=*/` comment): t is one of
wf, this, enc (the encoding struct `inst_`), entry (an rj_arith symbol), op (an instruction operand), flags
(`wf.cu().arithmetic_flags()`), var (a local), lit (a literal), lambda (commit lambda:
"cap", "params", "body" parts), expr. Only "v" (and a lambda's fields) are rendered; "t" is
recomputed and checked by the extractor.

A body is round-trip exact when it has no raw part, every callee is in CALLEES, every
assignment target is a local or a memory-descriptor field, and the parts render to the body's
tokens. Everything else is `hand`, with the reasons.
"""
import re

from cxx import (Tok, callees, is_ident, is_number, match_close, opens_template, pretty, sp,
                 spellings, split_top, template_close, tokenize)


class ParseError(ValueError):
    pass


# ---------------------------------------------------------------------------------------------
# Named templates. A template is a token string with holes `$name:kind`: `id` one name, `num`
# one number, `e` a balanced expression up to the next literal token of the template.

GUARDS = {
    # rocjitsu returns without effects when EXEC is zero (VALU bodies that need it).
    'exec_zero': 'if ( ! wf . exec ( ) ) { return ; }',
    # SALU bodies return when operand resolution has already failed.
    'execution_failed': 'if ( wf . instruction_execution_failed ( ) ) { return ; }',
    # DS with gds=1 is unimplemented.
    'gds_unimplemented': ('if ( inst_ . gds ) { wf . report_instruction_execution_error ( '
                          'amdgpu :: InstructionExecutionError :: UnimplementedInstruction ) ; '
                          'return ; }'),
    # execute_impl forwards DPP/SDWA encodings to execute_modifier_impl.
    'modifier_dispatch_dpp_sdwa': ('if ( inst_ . $f:id == amdgpu :: SRC_DPP || inst_ . $f:id == '
                                   'amdgpu :: SRC_SDWA ) { execute_modifier_impl ( wf ) ; '
                                   'return ; }'),
    'modifier_dispatch_dpp': ('if ( inst_ . $f:id == amdgpu :: SRC_DPP ) { '
                              'execute_modifier_impl ( wf ) ; return ; }'),
    'modifier_dispatch_sdwa': ('if ( inst_ . $f:id == amdgpu :: SRC_SDWA ) { '
                               'execute_modifier_impl ( wf ) ; return ; }'),
    # cdna5: DPP16 and DPP8 (`src0` = SRC_DPP8_FI_0/1) are forwarded.
    'modifier_dispatch_dpp_dpp8': ('if ( inst_ . $f:id == amdgpu :: SRC_DPP || amdgpu :: dpp :: '
                                   'is_src_dpp8 ( inst_ . $f:id ) ) { execute_modifier_impl ( wf ) '
                                   '; return ; }'),
    # semantics = the per-CU arithmetic semantics mode (bits 16-18 of arithmetic_flags()).
    'semantics_decl': ('const uint64_t semantics = wf . cu ( ) . arithmetic_flags ( ) & '
                       'RJ_ARITH_SEMANTICS_MASK ;'),
    # report an execution error (a wave flag, not a trap) and return when `if` holds.
    'reject': ('if ( $if:e ) { wf . report_instruction_execution_error ( '
               'amdgpu :: InstructionExecutionError :: $error:id ) ; return ; }'),
    # return without effects when `if` holds.
    'return_if': 'if ( $if:e ) { return ; }',
}

FLAG_IF = 'if ( $if:e ) { flags |= $bit:id ; }'


def _compile(t):
    out = []
    for w in t.split():
        if w.startswith('$') and ':' in w:
            name, kind = w[1:].split(':')
            out.append((name, kind))
        else:
            out.append(w)
    return out


_GUARDS = {k: _compile(v) for k, v in GUARDS.items()}
_FLAG_IF = _compile(FLAG_IF)


def tmatch(tmpl, toks):
    """Match a compiled template against token spellings; the hole values or None."""
    vals = {}

    def go(ti, k):
        if ti == len(tmpl):
            return k == len(toks)
        item = tmpl[ti]
        if isinstance(item, str):
            return k < len(toks) and toks[k] == item and go(ti + 1, k + 1)
        name, kind = item
        if kind in ('id', 'num'):
            if k >= len(toks):
                return False
            s = toks[k]
            if (kind == 'id' and not is_ident(s)) or (kind == 'num' and not is_number(s)):
                return False
            if name in vals and vals[name] != s:
                return False
            old = vals.get(name)
            vals[name] = s
            if go(ti + 1, k + 1):
                return True
            if old is None:
                vals.pop(name, None)
            return False
        # balanced expression, up to a position where the rest matches
        depth = 0
        for end in range(k, len(toks)):
            s = toks[end]
            if s in ('(', '[', '{'):
                depth += 1
            elif s in (')', ']', '}'):
                depth -= 1
                if depth < 0:
                    return False
            if depth == 0 and end >= k:
                vals[name] = toks[k:end + 1]
                if go(ti + 1, end + 1):
                    return True
        vals.pop(name, None)
        return False

    if not go(0, 0):
        return None
    return {k: (pretty(v) if isinstance(v, list) else v) for k, v in vals.items()}


def trender(tmpl, vals):
    out = []
    for item in tmpl:
        if isinstance(item, str):
            out.append(item)
        else:
            out.extend(spellings(tokenize(vals[item[0]])))
    return out


# ---------------------------------------------------------------------------------------------
# Vocabulary of callees (normalised callee paths, see cxx.callees) with their roles. A callee
# outside this table makes a body `hand`: that is how inline program-state code (PC updates,
# waitcnt targets, sleep, halt, cache maintenance, hwreg access, fork/join) is kept out of the
# generated shapes. Calls of a body-local lambda, and of LOCAL_METHODS on a local or
# OPERAND_METHODS on an operand, are in the vocabulary too.

ROLE_DOC = {
    'arith_helper': '`amdgpu::arith` glue helper: runs the rj-arith entries passed to it '
                    '(and, for some, entries it chooses itself; see routes.py)',
    'arith_entry': 'direct call of an `rj_arith_*` entry (SALU bodies, some lane helpers)',
    'arith_query': 'derives arithmetic flags or input properties without running an entry',
    'shared': 'hand-written shared executor called as `fn(*this, wf)` (port it by hand)',
    'wave_read': 'reads wave, MODE or CU state',
    'reg_read': 'reads or resolves registers (RegisterAccess, scalar/VGPR resolution)',
    'commit': 'writes wave state: registers, SCC, VCC, EXEC, execution errors',
    'dpp_sdwa': 'DPP/SDWA source staging, operand delegates and the VGPR write mask',
    'mem': 'memory descriptor: acquire, fill, address calculation, submission',
    'operand': 'operand and encoding-field decoding (op_sel, AGPR/ACC, GPR indexing)',
    'matrix': 'MFMA/SMFMAC lane permutation and scale operand helpers',
    'cast': 'type conversion',
}

CALLEES = {}


def _voc(role, *paths):
    for p in paths:
        assert p not in CALLEES, p
        CALLEES[p] = role


_voc('cast', 'uint64_t', 'uint32_t', 'uint16_t', 'uint8_t', 'int64_t', 'int32_t', 'int16_t',
     'int8_t', 'bool', 'double', 'static_cast', 'reinterpret_cast', 'std::bit_cast',
     'std::optional')
_voc('arith_helper', *('amdgpu::arith::' + h for h in (
    'exec_dense_fp_matrix', 'exec_sparse_matrix', 'execute_bf16_widen_sdwa', 'execute_binary32',
    'execute_byte_conversion_sdwa', 'execute_byte_pack', 'execute_carry32',
    'execute_cdna_float_unary', 'execute_cdna_integral_unary', 'execute_compare',
    'execute_conditional', 'execute_conversion16_sdwa', 'execute_conversion32_sdwa',
    'execute_division', 'execute_dot2_f32', 'execute_ds_permute', 'execute_ds_swizzle',
    'execute_exponent_sdwa', 'execute_float64_word', 'execute_float_binary16',
    'execute_float_binary16_sdwa', 'execute_float_binary32', 'execute_float_binary64',
    'execute_float_compare', 'execute_float_conversion', 'execute_float_fma32',
    'execute_float_pack', 'execute_float_ternary16', 'execute_float_ternary32',
    'execute_float_ternary64', 'execute_float_unary16', 'execute_float_unary32',
    'execute_float_unary64', 'execute_fmac64', 'execute_fp8_widen_sdwa',
    'execute_half_exponent_sdwa', 'execute_integer16', 'execute_mad64', 'execute_mixed_fma',
    'execute_move32', 'execute_normalized_sdwa', 'execute_packed_binary16',
    'execute_packed_binary32', 'execute_packed_fma16', 'execute_packed_fma32',
    'execute_packed_fmac_sdwa', 'execute_pair_move', 'execute_permlane_swap', 'execute_qsad',
    'execute_read_lane', 'execute_saturating_pack_sdwa', 'execute_scaled_conversion',
    'execute_screen_partition', 'execute_sdwa_binary32', 'execute_sdwa_carry32',
    'execute_sdwa_selection', 'execute_shift64', 'execute_shift_add64', 'execute_swap',
    'execute_ternary32', 'execute_unary32', 'execute_wide_scaled_narrow',
    'execute_wide_scaled_widen', 'execute_widen32_to_pair', 'execute_write_lane',
    'sdwa_half_math_writer', 'try_cdna4_perm_b32', 'try_execute_sdwa_integer32',
    # cdna5
    'execute_binary64', 'execute_dual_pair', 'execute_dual_zero_moves',
    'execute_group_permutation', 'execute_literal_fma64', 'execute_mad64_nc',
    'execute_mixed_bf16', 'execute_packed_bf16', 'execute_packed_f64',
    'execute_packed_permutation', 'execute_packed_u64', 'execute_permlane16',
    'execute_pseudo_scalar', 'try_add_shift2', 'try_cndmask_inplace_ones', 'try_move_vgpr_half',
    'try_vop2_logic')))
_voc('arith_query', 'amdgpu::arith::float32_flags',
     'amdgpu::arith::gfx950_constant_compare_reads_inputs')
_voc('shared', *('amdgpu::' + h for h in (
    'execute_buffer_wbl2_mubuf', 'execute_ds_nop_ds', 'execute_s_atc_probe_buffer_smem',
    'execute_s_atc_probe_smem', 'execute_s_barrier_sopp', 'execute_s_icache_inv_sopp',
    'execute_s_memrealtime_smem', 'execute_s_memtime_smem', 'execute_s_rfe_b64_sop1',
    'execute_s_rfe_restore_b64_sop2', 'execute_s_sendmsg_sopp', 'execute_s_sendmsghalt_sopp',
    'execute_s_set_gpr_idx_idx_sop1', 'execute_s_set_gpr_idx_mode_sopp',
    'execute_s_set_gpr_idx_off_sopp', 'execute_s_set_gpr_idx_on_sopc',
    'execute_s_set_valu_coexec_mode_sopp', 'execute_s_sethalt_sopp', 'execute_s_setkill_sopp',
    'execute_s_setprio_sopp', 'execute_s_setvskip_sopc', 'execute_s_trap_sopp',
    'execute_s_wakeup_sopp', 'execute_v_clrexcp_vop1', 'execute_v_clrexcp_vop3',
    'execute_v_nop_vop1', 'execute_v_nop_vop3')))
_voc('wave_read', 'wf.cu', 'wf.cu(...).arithmetic_flags', 'cu.arithmetic_flags', 'wf.exec',
     'wf.exec_raw', 'wf.vcc', 'wf.vcc_mask', 'wf.wf_size', 'wf.dx10_clamp', 'wf.fp16_ovfl',
     'wf.fp_denorm_mode_f16_f64', 'wf.fp_denorm_mode_f32', 'wf.fp_round_mode_f16_f64',
     'wf.fp_round_mode_f32', 'wf.ieee_mode', 'wf.lds_base', 'wf.lds_size', 'wf.m0',
     'wf.read_scc', 'wf.sgpr_alloc', 'wf.vgpr_alloc', 'wf.vgpr_alloc(...).contains',
     'wf.vgpr_write_mask', 'wf.status_raw', 'wf.wf_id', 'wf.wg_id', 'wf.process_id',
     'wf.cu(...).arch', 'cu.observes_register_access', 'wf.instruction_execution_failed')
_voc('reg_read', 'amdgpu::RegisterAccess', 'amdgpu::RegisterAccess(...).read_scalar',
     'amdgpu::RegisterAccess(...).read_scalar64', 'amdgpu::RegisterAccess(...).read_vgpr',
     'amdgpu::RegisterAccess(...).read_vgpr_region',
     'amdgpu::RegisterAccess(...).read_vgpr_region(...).lanes', 'registers.read_scalar',
     'registers.read_scalar64', 'amdgpu::read_scalar_register', 'amdgpu::read_wave_mask_scalar',
     'amdgpu::resolve_scalar_register_range', 'amdgpu::resolve_scalar_destination_range',
     'amdgpu::relative_scalar_selector', 'amdgpu::read_scalar_f16_carrier')
_voc('commit', 'wf.set_vcc_mask', 'wf.set_exec', 'wf.set_vcc_raw', 'wf.write_scc',
     'wf.write_exec', 'registers.write_scalar', 'registers.write_scalar64',
     'amdgpu::RegisterAccess(...).write_scalar', 'amdgpu::RegisterAccess(...).write_scalar64',
     'amdgpu::write_explicit_lane_mask', 'amdgpu::write_wave_mask_scalar',
     'amdgpu::scalar_write_range', 'wf.report_instruction_execution_error', 'wf.write_exec_lo')
_voc('dpp_sdwa', 'amdgpu::dpp::make_dpp_plan', 'amdgpu::dpp::apply_dpp',
     'amdgpu::dpp::apply_source_modifiers', 'amdgpu::dpp::dpp_source_suppressed_result',
     'amdgpu::sdwa::stage_source', 'dpp_write_mask_scope_.bind', 'dpp_write_mask_scope_.restore',
     'amdgpu::dpp::is_src_dpp8', 'amdgpu::dpp::apply_dpp8', 'amdgpu::dpp::dpp_compare_result')
_voc('mem', 'acquire_data', 'set_data', 'std::move', 'std::memcpy', 'std::swap',
     'ds_calculate_addresses', 'flat_calculate_addresses', 'mubuf_calculate_addresses',
     'mtbuf_calculate_addresses', 'smem_calculate_address', 'amdgpu::mtype_from_flags_gfx9',
     'amdgpu::mtype_from_flags_gfx940', 'amdgpu::prepare_lds_destination',
     'amdgpu::prepare_buffer_format', 'amdgpu::capture_buffer_format_store', 'amdgpu::ds_address',
     'amdgpu::mtype_from_flags_gfx12', 'amdgpu::gfx12_atomic_returns')
_voc('operand', 'amdgpu::vop3_opsel', 'Isa::resolved_vgpr_offset', 'amdgpu::apply_gpr_idx',
     'amdgpu::apply_gpr_idx_to_mma_base', 'amdgpu::dst_base', 'amdgpu::src_base',
     'amdgpu::resolve_acc', 'cdna4::resolve_acc', 'amdgpu::pk16_src_needs_narrowing',
     'amdgpu::dot2_src_needs_half_replication', 'amdgpu::is_inline_float_src',
     'amdgpu::packed_integer_negations', 'uses_data1', 'amdgpu::true16_source_byte_mask',
     'amdgpu::e32_word_operand', 'amdgpu::e32_packed_vgpr_operand', 'amdgpu::relative_vgpr_index',
     'amdgpu::relative_vgpr_index(...).has_value', 'amdgpu::dot_packed16::inline_word')
_voc('matrix', 'amdgpu::mfma_permuted_lane_mask', 'amdgpu::permute_a_lane',
     'amdgpu::permute_b_lane', 'amdgpu::read_mfma_scale_e8m0')

# Methods callable on a body local (results of resolution helpers, the memory descriptor `d`,
# RegisterAccess objects) and on an instruction operand.
LOCAL_METHODS = {'failed', 'value', 'valid', 'lane', 'lanes', 'copy_dwords_lane_major', 'get',
                 'value_or', 'resize', 'read_scalar', 'read_scalar64', 'write_scalar',
                 'write_scalar64', 'read_vgpr', 'bind', 'restore'}
OPERAND_METHODS = {'size_bits', 'vgpr_msb_role', 'decoded_vgpr', 'encoding_value', 'vgpr_count'}

# Types a body may construct with `T name(args);`.
CTOR_TYPES = {'ScopedOperandDelegate', 'amdgpu::RegisterAccess', 'Operand'}


def callee_ok(path, local=(), operands=()):
    if path in CALLEES or path.startswith('rj_arith_'):
        return True
    if path in local:
        return True  # a body-local lambda
    root = re.match(r'[A-Za-z_]\w*', path)
    if root and root.group() in local:
        last = re.split(r'\.|->', path)[-1]
        return last in LOCAL_METHODS or last in OPERAND_METHODS
    if root and root.group() in operands:
        last = path.split('.')[-1]
        return last in OPERAND_METHODS
    return False


def callee_role(path):
    if path.startswith('rj_arith_'):
        return 'arith_entry'
    return CALLEES.get(path)


# ---------------------------------------------------------------------------------------------
# Statement parsing

class Ctx:
    """Per-body context: operand names (from the clang AST), locals declared so far."""

    def __init__(self, operands=(), line_of=None):
        self.operands = set(operands)
        self.locals = []
        self.line_of = line_of or (lambda off: 0)


def split_stmts(toks):
    """Split a token list (the inside of a block) into statements."""
    out = []
    i = 0
    n = len(toks)
    while i < n:
        j = _stmt_end(toks, i)
        out.append(toks[i:j + 1])
        i = j + 1
    return out


def _stmt_end(toks, i):
    s = sp(toks[i])
    if s in ('if', 'for', 'while', 'switch'):
        # keyword ( ... ) { ... } [else ...]
        k = i + 1
        if s == 'if' and k < len(toks) and sp(toks[k]) == 'constexpr':
            k += 1
        k = match_close(toks, k)
        if k + 1 < len(toks) and sp(toks[k + 1]) == '{':
            k = match_close(toks, k + 1)
        else:
            k = _stmt_end(toks, k + 1)
        if s == 'if' and k + 1 < len(toks) and sp(toks[k + 1]) == 'else':
            if k + 2 < len(toks) and sp(toks[k + 2]) == '{':
                k = match_close(toks, k + 2)
            else:
                k = _stmt_end(toks, k + 2)
        return k
    if s == '{':
        return match_close(toks, i)
    depth = 0
    for j in range(i, len(toks)):
        t = sp(toks[j])
        if t in ('(', '[', '{'):
            depth += 1
        elif t in (')', ']', '}'):
            depth -= 1
        elif t == ';' and depth == 0:
            return j
    raise ParseError('statement without ;')


_ASSIGN_OPS = {'=', '|=', '&=', '+=', '-=', '*=', '<<=', '>>=', '^=', '/=', '%='}


def parse_stmts(toks, ctx):
    try:
        stmts = split_stmts(toks)
    except (ParseError, ValueError) as e:
        # keep the block verbatim as one raw part (the body becomes `hand`)
        return [_raw(toks, ctx, f'statements not split: {e}')]
    return [parse_stmt(st, ctx) for st in stmts]


def _raw(st, ctx, why):
    return {'k': 'raw', 'text': pretty(st), 'line': ctx.line_of(st[0].off) if st and
            isinstance(st[0], Tok) else 0, 'why': why}


def parse_stmt(st, ctx):
    try:
        return _parse_stmt(st, ctx)
    except (ParseError, ValueError) as e:
        return _raw(st, ctx, f'parse: {e}')


def _parse_stmt(st, ctx):
    ss = spellings(st)
    for g, tmpl in _GUARDS.items():
        v = tmatch(tmpl, ss)
        if v is not None:
            part = {'k': 'guard', 'g': g}
            if v:
                part['v'] = v
            if g == 'semantics_decl':
                ctx.locals.append('semantics')
            return part
    v = tmatch(_FLAG_IF, ss)
    if v is not None:
        return {'k': 'flag_if', 'if': v['if'], 'bit': v['bit']}
    head = ss[0]
    if head == 'if':
        return _parse_if(st, ctx)
    if head == 'for':
        if ss[1] != '(':
            raise ParseError('for')
        c = match_close(st, 1)
        hdr = split_top(st[2:c], ';')
        if len(hdr) != 3 or ss[c + 1] != '{' or match_close(st, c + 1) != len(st) - 1:
            raise ParseError('for form')
        inner = Ctx(ctx.operands, ctx.line_of)
        inner.locals = list(ctx.locals)
        init = hdr[0]
        if len(init) >= 2 and is_ident(sp(init[1])):
            inner.locals.append(sp(init[1]))
        return {'k': 'for', 'init': pretty(hdr[0]), 'cond': pretty(hdr[1]),
                'step': pretty(hdr[2]), 'body': parse_stmts(st[c + 2:-1], inner)}
    if head == 'return':
        if ss == ['return', ';']:
            return {'k': 'return'}
        return {'k': 'return', 'v': pretty(st[1:-1])}
    if ss == ['continue', ';']:
        return {'k': 'continue'}
    if ss == ['break', ';']:
        return {'k': 'break'}
    if head == '{':
        if match_close(st, 0) != len(st) - 1:
            raise ParseError('block')
        return {'k': 'block', 'body': _block(st[1:-1], ctx)}
    if head in ('while', 'switch', 'do', 'goto', 'else'):
        raise ParseError(f'{head} statement')
    if ss[-1] != ';':
        raise ParseError('expected ;')
    body = st[:-1]
    # modifiers word
    m = _parse_modifiers(body, ctx)
    if m is not None:
        return m
    d = _parse_decl(body, ctx)
    if d is not None:
        return d
    a = _parse_assign(body, ctx)
    if a is not None:
        return a
    c = _parse_call(body, ctx)
    if c is not None:
        return c
    return {'k': 'expr', 'v': pretty(body)}


def _parse_if(st, ctx):
    ss = spellings(st)
    c = match_close(st, 1)
    if c + 1 >= len(st) or ss[c + 1] != '{':
        raise ParseError('if without braces')
    e = match_close(st, c + 1)
    part = {'k': 'if', 'cond': pretty(st[2:c]), 'then': _block(st[c + 2:e], ctx)}
    rest = st[e + 1:]
    if rest:
        if sp(rest[0]) != 'else':
            raise ParseError('if trailer')
        if len(rest) > 1 and sp(rest[1]) == 'if':
            part['elif'] = _parse_if(rest[1:], ctx)
        elif len(rest) > 1 and sp(rest[1]) == '{' and match_close(rest, 1) == len(rest) - 1:
            part['else'] = _block(rest[2:-1], ctx)
        else:
            raise ParseError('else without braces')
    return part


def _block(toks, ctx):
    inner = Ctx(ctx.operands, ctx.line_of)
    inner.locals = list(ctx.locals)
    return parse_stmts(toks, inner)


_MOD_TERM_IF = _compile('( $if:e ? $bit:id : 0u )')
_MOD_TERM_TIMES = _compile('( $times:e * $bit:id )')


def _mod_terms(toks):
    terms = []
    for t in split_top_op(toks, '|'):
        ss = spellings(t)
        v = tmatch(_MOD_TERM_IF, ss)
        if v is not None and v['bit'].startswith('RJ_ARITH_'):
            terms.append({'bit': v['bit'], 'if': v['if']})
            continue
        v = tmatch(_MOD_TERM_TIMES, ss)
        if v is not None and v['bit'].startswith('RJ_ARITH_'):
            terms.append({'bit': v['bit'], 'times': v['times']})
            continue
        if len(ss) == 1 and (is_number(ss[0]) or ss[0].startswith('RJ_ARITH_')):
            terms.append({'lit': ss[0]})
            continue
        return None
    return terms


def split_top_op(toks, op):
    parts = [[]]
    depth = 0
    for t in toks:
        s = sp(t)
        if s in ('(', '[', '{'):
            depth += 1
        elif s in (')', ']', '}'):
            depth -= 1
        if s == op and depth == 0:
            parts.append([])
        else:
            parts[-1].append(t)
    return parts


def _parse_modifiers(body, ctx):
    ss = spellings(body)
    if 'modifiers' not in ss:
        return None
    k = ss.index('modifiers')
    if k + 1 >= len(ss) or ss[k + 1] not in ('=', '|='):
        return None
    prefix = ss[:k]
    if ss[k + 1] == '|=' and prefix:
        return None
    if ss[k + 1] == '=' and prefix not in (['const', 'uint64_t'], ['uint64_t']):
        return None
    terms = _mod_terms(body[k + 2:])
    if terms is None:
        return None
    if ss[k + 1] == '=':
        ctx.locals.append('modifiers')
        return {'k': 'modifiers', 'decl': ' '.join(prefix), 'terms': terms}
    return {'k': 'modifiers', 'op': '|=', 'terms': terms}


def _decl_split(ss):
    """(index of the declarator name, index of the initializer token) or None."""
    depth = 0
    angle = 0
    for k, s in enumerate(ss):
        if s in ('(', '[', '{') and depth == 0 and angle == 0:
            return (k - 1, k) if k >= 1 else None
        if s in ('(', '[', '{'):
            depth += 1
        elif s in (')', ']', '}'):
            depth -= 1
        elif s == '<' and depth == 0 and opens_template(ss, k):
            angle += 1
        elif s == '>' and depth == 0 and angle:
            angle -= 1
        elif s == '>>' and depth == 0 and angle:
            angle -= 2
        elif s in _ASSIGN_OPS and depth == 0 and angle == 0:
            return (k - 1, k) if k >= 1 else None
    return (len(ss) - 1, len(ss))


_TYPE_END_OK = {'>', '&', '*', '&&', 'auto'}


def _parse_decl(body, ctx):
    ss = spellings(body)
    attr = ''
    off = 0
    if ss[:2] == ['[', '[']:
        e = match_close(ss, 0)
        attr = pretty(body[2:e - 1])
        off = e + 1
    sub = body[off:]
    s2 = ss[off:]
    r = _decl_split(s2)
    if r is None:
        return None
    ni, ii = r
    if ni < 1 or not is_ident(s2[ni]):
        return None
    prev = s2[ni - 1]
    if not (is_ident(prev) or prev in _TYPE_END_OK):
        return None
    if prev in ('return',) or s2[0] in ('return', 'delete', 'throw'):
        return None
    if s2[0] in ('(', '*', '&', '!', '~', '-', '++', '--'):
        return None
    if ii < len(s2) and s2[ii] not in ('=', '(', '{', '['):
        return None
    part = {'k': 'decl'}
    if attr:
        part['attr'] = attr
    part['type'] = pretty(sub[:ni])
    part['name'] = s2[ni]
    rest = sub[ii:]
    rs = spellings(rest)
    if rs and rs[0] == '[':
        e = match_close(rest, 0)
        part['array'] = pretty(rest[1:e])
        rest = rest[e + 1:]
        rs = rs[e + 1:]
    if rs and rs[0] == ',':
        # more declarators of the same type: `T a[n], b[n];` (no initializers)
        more = []
        for d in split_top(rest[1:]):
            ds = spellings(d)
            if not ds or not is_ident(ds[0]):
                raise ParseError('declarator list')
            item = {'name': ds[0]}
            if len(ds) > 1:
                if ds[1] != '[' or match_close(d, 1) != len(d) - 1:
                    raise ParseError('declarator list')
                item['array'] = pretty(d[2:-1])
            more.append(item)
            ctx.locals.append(ds[0])
        part['more'] = more
        rest = []
        rs = []
    if not rs:
        pass
    elif rs[0] == '=':
        part['init'] = _arg_or_expr(rest[1:], ctx)
    elif rs[0] == '(' and match_close(rest, 0) == len(rest) - 1:
        part['ctor'] = _args(rest[1:-1], ctx)
    elif rs[0] == '{' and match_close(rest, 0) == len(rest) - 1:
        part['brace'] = _args(rest[1:-1], ctx)
    else:
        raise ParseError('declarator')
    ctx.locals.append(part['name'])
    return part


def _parse_assign(body, ctx):
    ss = spellings(body)
    depth = 0
    for k, s in enumerate(ss):
        if s in ('(', '[', '{'):
            depth += 1
        elif s in (')', ']', '}'):
            depth -= 1
        elif depth == 0 and s in _ASSIGN_OPS:
            if k == 0:
                raise ParseError('assignment without target')
            return {'k': 'assign', 'lhs': pretty(body[:k]), 'op': s,
                    'rhs': _arg_or_expr(body[k + 1:], ctx)}
    return None


def _parse_call(body, ctx):
    ss = spellings(body)
    if ss[-1] != ')':
        return None
    o = _open_of_last(ss)
    if o is None or o == 0:
        return None
    fn_end = o
    targs = None
    if ss[o - 1] in ('>', '>>'):
        # template arguments
        depth = 0
        k = o - 1
        while k >= 0:
            if ss[k] == '>':
                depth += 1
            elif ss[k] == '>>':
                depth += 2
            elif ss[k] == '<':
                depth -= 1
                if depth == 0:
                    break
            k -= 1
        if k <= 0 or not opens_template(ss, k):
            return None
        targs = [pretty(a) for a in split_top(body[k + 1:o - 1])]
        fn_end = k
    fn = body[:fn_end]
    fs = spellings(fn)
    if not fs or not is_ident(fs[-1]):
        return None
    # the callee must be a postfix chain (names, ::, ., ->, calls)
    if any(s in ('=', '?', '|', '&&', '||', '+', '-', '<<', '==') for s in _top_level(fs)):
        return None
    part = {'k': 'call', 'fn': pretty(fn)}
    if targs is not None:
        part['targs'] = targs
    part['args'] = _args(body[o + 1:-1], ctx)
    return part


def _top_level(ss):
    depth = 0
    for s in ss:
        if s in ('(', '[', '{'):
            depth += 1
        elif s in (')', ']', '}'):
            depth -= 1
        elif depth == 0:
            yield s


def _open_of_last(ss):
    depth = 0
    for k in range(len(ss) - 1, -1, -1):
        if ss[k] in (')', ']', '}'):
            depth += 1
        elif ss[k] in ('(', '[', '{'):
            depth -= 1
            if depth == 0:
                return k if ss[k] == '(' else None
    return None


def _args(toks, ctx):
    if not toks:
        return []
    return [_arg(a, ctx) for a in split_top(toks)]


ARITH_FLAGS = 'wf.cu().arithmetic_flags()'


def _arg(toks, ctx):
    ss = spellings(toks)
    if not ss:
        raise ParseError('empty argument')
    name = toks[0].name if isinstance(toks[0], Tok) else ''
    if ss[0] == '[':
        a = _lambda(toks, ctx)
    else:
        a = {'t': arg_type(ss, ctx), 'v': pretty(toks)}
    if name:
        a['name'] = name
    return a


def _arg_or_expr(toks, ctx):
    """An initializer or right-hand side: a lambda object or expression text."""
    ss = spellings(toks)
    if ss and ss[0] == '[':
        return _lambda(toks, ctx)
    return pretty(toks)


def arg_type(ss, ctx):
    if len(ss) == 1:
        s = ss[0]
        if s == 'wf':
            return 'wf'
        if s == 'inst_':
            return 'enc'
        if s.startswith('rj_arith_'):
            return 'entry'
        if s in ctx.operands:
            return 'op'
        if s in ctx.locals:
            return 'var'
        if is_number(s) or s in ('true', 'false', 'nullptr'):
            return 'lit'
    if ss == ['*', 'this']:
        return 'this'
    if pretty(ss) == ARITH_FLAGS:
        return 'flags'
    return 'expr'


def _lambda(toks, ctx):
    ss = spellings(toks)
    c = match_close(toks, 0)
    cap = pretty(toks[1:c])
    k = c + 1
    params = None
    if k < len(ss) and ss[k] == '(':
        e = match_close(toks, k)
        params = pretty(toks[k + 1:e])
        k = e + 1
    ret = None
    if k < len(ss) and ss[k] == '->':
        r = k + 1
        while r < len(ss) and ss[r] != '{':
            r += 1
        ret = pretty(toks[k + 1:r])
        k = r
    if k >= len(ss) or ss[k] != '{' or match_close(toks, k) != len(ss) - 1:
        raise ParseError('lambda form')
    inner = Ctx(ctx.operands, ctx.line_of)
    inner.locals = list(ctx.locals)
    if params:
        for p in split_top(toks[c + 2:e]):
            if p and is_ident(sp(p[-1])):
                inner.locals.append(sp(p[-1]))
    lam = {'t': 'lambda', 'cap': cap}
    if params is not None:
        lam['params'] = params
    if ret is not None:
        lam['ret'] = ret
    lam['body'] = parse_stmts(toks[k + 1:-1], inner)
    return lam


# ---------------------------------------------------------------------------------------------
# Rendering (record -> token spellings)

def _toks(text):
    return spellings(tokenize(text))


def render_value(v):
    if isinstance(v, dict):
        if v.get('t') == 'lambda':
            out = ['['] + _toks(v['cap']) + [']']
            if 'params' in v:
                out += ['('] + _toks(v['params']) + [')']
            if 'ret' in v:
                out += ['->'] + _toks(v['ret'])
            out += ['{'] + render_parts(v['body']) + ['}']
            return out
        return _toks(v['v'])
    return _toks(v)


def render_args(args):
    out = []
    for i, a in enumerate(args):
        if i:
            out.append(',')
        out += render_value(a)
    return out


def render_part(p):
    k = p['k']
    if k == 'guard':
        return trender(_GUARDS[p['g']], p.get('v', {}))
    if k == 'flag_if':
        return trender(_FLAG_IF, p)
    if k == 'modifiers':
        out = _toks(p['decl']) + ['modifiers', '='] if 'decl' in p else ['modifiers', '|=']
        for i, t in enumerate(p['terms']):
            if i:
                out.append('|')
            if 'lit' in t:
                out += _toks(t['lit'])
            elif 'if' in t:
                out += ['('] + _toks(t['if']) + ['?', t['bit'], ':', '0u', ')']
            else:
                out += ['('] + _toks(t['times']) + ['*', t['bit'], ')']
        return out + [';']
    if k == 'call':
        out = _toks(p['fn'])
        if 'targs' in p:
            out += ['<'] + _join(p['targs']) + ['>']
        return out + ['('] + render_args(p['args']) + [')', ';']
    if k == 'decl':
        out = []
        if 'attr' in p:
            out += ['[', '['] + _toks(p['attr']) + [']', ']']
        out += _toks(p['type']) + [p['name']]
        if 'array' in p:
            out += ['['] + _toks(p['array']) + [']']
        if 'init' in p:
            out += ['='] + render_value(p['init'])
        elif 'ctor' in p:
            out += ['('] + render_args(p['ctor']) + [')']
        elif 'brace' in p:
            out += ['{'] + render_args(p['brace']) + ['}']
        for m in p.get('more', ()):
            out += [',', m['name']]
            if 'array' in m:
                out += ['['] + _toks(m['array']) + [']']
        return out + [';']
    if k == 'assign':
        return _toks(p['lhs']) + [p['op']] + render_value(p['rhs']) + [';']
    if k == 'if':
        out = ['if', '('] + _toks(p['cond']) + [')', '{'] + render_parts(p['then']) + ['}']
        if 'elif' in p:
            out += ['else'] + render_part(p['elif'])
        elif 'else' in p:
            out += ['else', '{'] + render_parts(p['else']) + ['}']
        return out
    if k == 'for':
        return (['for', '('] + _toks(p['init']) + [';'] + _toks(p['cond']) + [';'] +
                _toks(p['step']) + [')', '{'] + render_parts(p['body']) + ['}'])
    if k == 'return':
        return ['return'] + (_toks(p['v']) if 'v' in p else []) + [';']
    if k in ('continue', 'break'):
        return [k, ';']
    if k == 'expr':
        return _toks(p['v']) + [';']
    if k == 'block':
        return ['{'] + render_parts(p['body']) + ['}']
    if k == 'raw':
        return _toks(p['text'])
    raise KeyError(f'unknown part kind {k}')


def _join(items):
    out = []
    for i, t in enumerate(items):
        if i:
            out.append(',')
        out += _toks(t)
    return out


def render_parts(parts):
    out = []
    for p in parts:
        out += render_part(p)
    return out


SIGNATURE = {'impl': 'void {cls} :: execute_impl ( amdgpu :: Wavefront & wf ) {{',
             'modifier': 'void {cls} :: execute_modifier_impl ( amdgpu :: Wavefront & wf ) {{'}


def render_record(rec):
    """Token spellings of the whole definition a record describes."""
    out = ['RJ_NOINLINE'] if rec.get('noinline') else []
    out += SIGNATURE[rec['body']].format(cls=rec['class']).split()
    out += render_parts(rec['parts'])
    out.append('}')
    return out


# ---------------------------------------------------------------------------------------------
# Walking parts

def walk(parts):
    """Every part, nested parts included (if/else/for bodies, lambda bodies)."""
    for p in parts:
        yield p
        for key in ('then', 'else', 'body'):
            if key in p:
                yield from walk(p[key])
        if 'elif' in p:
            yield from walk([p['elif']])
        for v in values_of(p):
            if isinstance(v, dict) and v.get('t') == 'lambda':
                yield from walk(v['body'])


def values_of(p):
    for key in ('args', 'ctor', 'brace'):
        for a in p.get(key, ()):
            yield a
    for key in ('init', 'rhs'):
        if key in p:
            yield p[key]


def texts(p):
    """The expression texts of one part (not nested parts)."""
    k = p['k']
    if k == 'guard':
        return list(p.get('v', {}).values())
    if k == 'flag_if':
        return [p['if']]
    if k == 'modifiers':
        return [t.get('if') or t.get('times') or t.get('lit') for t in p['terms']]
    if k == 'call':
        return [p['fn'] + '()'] + list(p.get('targs', [])) + [a['v'] for a in p['args'] if 'v' in a]
    if k == 'decl':
        out = [p['type']]
        for key in ('init',):
            if key in p and isinstance(p[key], str):
                out.append(p[key])
        for key in ('ctor', 'brace'):
            out += [a['v'] for a in p.get(key, ()) if 'v' in a]
        if 'array' in p:
            out.append(p['array'])
        out += [m['array'] for m in p.get('more', ()) if 'array' in m]
        return out
    if k == 'assign':
        return [p['lhs']] + ([p['rhs']] if isinstance(p['rhs'], str) else [])
    if k == 'if':
        return [p['cond']]
    if k == 'for':
        return [p['init'], p['cond'], p['step']]
    if k in ('return', 'expr'):
        return [p['v']] if 'v' in p else []
    return []
