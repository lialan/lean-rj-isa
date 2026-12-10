// SPDX-License-Identifier: MIT
/// @file rjhip.cpp
/// @brief rjhip: the HIP host API a gfx1250 corpus program uses, served by the O3 recorder
/// (docs/o3.md, "gfx1250").
///
/// The corpus programs (rocjitsu-test-corpus `semantics/gfx1250`, `guitar_hero_cdna5`, the
/// HipKittens naive gemm) are linked against this library instead of the HIP runtime. Device
/// memory is a host shadow at fixed device addresses (a bump allocator from 0x10000000, 64 KiB
/// aligned); every kernel launch becomes one O3 fixture: the launch (code object, kernel, grid,
/// workgroup, dynamic LDS, the kernarg segment built from the AMDHSA metadata as the HIP runtime
/// lays it out, every live allocation) is written as a spec directory and recorded in rocjitsu by
/// kernelrec5 (oracle/kernel/cdna5), which also returns the allocations after the dispatch; they
/// become the shadows' contents, so the program's own oracle checks rocjitsu's results.
///
/// Environment:
///   RJHIP_OUT       directory for the launches
///                   (<OUT>/<program>#<n>/{spec,rec.json,final.bin,recorder.log})
///   RJHIP_PROGRAM   fixture prefix (default: the executable's name)
///   RJHIP_RECORDER  the kernelrec5 binary
///   RJHIP_CONFIG    rocjitsu config (gfx1250_mi455x.json); RJHIP_CONFIG_LABEL its recorded label
///   RJHIP_CORPUS    corpus identity passed to the recorder
///   RJHIP_ARTIFACT_LABEL  recorded artifact label of the program's fat binary (default: path)
/// Hidden kernel arguments follow docs/launch.md "Kernarg" (the `clr` convention): block counts,
/// group sizes, remainders, grid dims and the dynamic LDS size; every other hidden byte is 0.
#include <hip/hip_runtime_api.h>

#include <cerrno>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fcntl.h>
#include <fstream>
#include <map>
#include <memory>
#include <optional>
#include <sstream>
#include <string>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>
#include <vector>

struct ihipModule_t {
  std::string artifact;       ///< path the recorder loads (fat binary or code object)
  std::vector<uint8_t> elf;   ///< the gfx1250 code object
};
struct ihipModuleSymbol_t {
  ihipModule_t *module = nullptr;
  std::string name;
};
struct ihipEvent_t {
  int unused = 0;
};

namespace {

constexpr uint64_t kHeapBase = 0x10000000ULL;
constexpr uint64_t kHeapLimit = 0xE0000000ULL;
constexpr uint64_t kAlign = 0x10000ULL;
constexpr uint64_t kKernargAddr = 0x400000ULL;

[[noreturn]] void fatal(const std::string &m) {
  std::fprintf(stderr, "rjhip: %s\n", m.c_str());
  std::fflush(nullptr);
  std::_Exit(70);
}

std::string env(const char *k, const char *dflt = "") {
  const char *v = std::getenv(k);
  return v ? v : dflt;
}

// ---- device memory -------------------------------------------------------------------------

struct Allocation {
  uint64_t addr = 0;
  std::vector<uint8_t> bytes;
};

struct State {
  std::map<uint64_t, Allocation> heap; ///< by device address
  uint64_t next = kHeapBase;
  std::map<const void *, ihipModuleSymbol_t *> functions; ///< host stub -> kernel
  std::vector<std::unique_ptr<ihipModule_t>> modules;
  std::vector<std::unique_ptr<ihipModuleSymbol_t>> symbols;
  struct Config {
    dim3 grid, block;
    size_t shared = 0;
  };
  std::vector<Config> configs;
  hipError_t last = hipSuccess;
  uint32_t launches = 0;
  std::map<std::string, uint32_t> func_attr_lds; ///< kernel -> max dynamic LDS attribute
};

State &state() {
  static State s;
  return s;
}

/// The allocation holding [addr, addr + n), or null.
Allocation *find(uint64_t addr, size_t n) {
  auto &h = state().heap;
  auto it = h.upper_bound(addr);
  if (it == h.begin())
    return nullptr;
  --it;
  Allocation &a = it->second;
  if (addr < a.addr || addr - a.addr > a.bytes.size() || n > a.bytes.size() - (addr - a.addr))
    return nullptr;
  return &a;
}

bool is_device(const void *p) {
  const auto a = reinterpret_cast<uint64_t>(p);
  return a >= kHeapBase && a < kHeapLimit && find(a, 0) != nullptr;
}

// ---- code objects --------------------------------------------------------------------------

std::vector<uint8_t> read_file(const std::string &path) {
  std::ifstream f(path, std::ios::binary);
  if (!f)
    fatal("cannot read " + path);
  return std::vector<uint8_t>((std::istreambuf_iterator<char>(f)), std::istreambuf_iterator<char>());
}

uint64_t le(const uint8_t *p, unsigned n) {
  uint64_t v = 0;
  for (unsigned i = 0; i < n; ++i)
    v |= uint64_t{p[i]} << (8 * i);
  return v;
}

/// The gfx1250 entry of an uncompressed Clang offload bundle.
std::vector<uint8_t> bundle_gfx1250(const uint8_t *b) {
  static const char magic[] = "__CLANG_OFFLOAD_BUNDLE__";
  if (std::memcmp(b, magic, 24) != 0)
    fatal("fat binary is not an uncompressed Clang offload bundle");
  const uint64_t n = le(b + 24, 8);
  const uint8_t *p = b + 32;
  for (uint64_t i = 0; i < n; ++i) {
    const uint64_t off = le(p, 8), size = le(p + 8, 8), idlen = le(p + 16, 8);
    const std::string id(reinterpret_cast<const char *>(p + 24), idlen);
    p += 24 + idlen;
    const auto dash = id.rfind("--");
    const std::string target = dash == std::string::npos ? "" : id.substr(dash + 2);
    if (target == "gfx1250" || target.rfind("gfx1250:", 0) == 0)
      return std::vector<uint8_t>(b + off, b + off + size);
  }
  fatal("no gfx1250 entry in the offload bundle");
}

// A minimal msgpack reader for the AMDHSA metadata note (the subset LLVM emits).
struct Mp {
  enum Kind { Nil, Bool, Int, Str, Arr, Map } kind = Nil;
  uint64_t i = 0;
  std::string s;
  std::vector<Mp> a;
  std::vector<std::string> keys; ///< map keys, parallel to `vals`
  std::vector<Mp> vals;
  const Mp *field(const std::string &k) const {
    for (size_t i = 0; i < keys.size(); ++i)
      if (keys[i] == k)
        return &vals[i];
    return nullptr;
  }
};

struct MpReader {
  const uint8_t *p, *end;
  uint8_t u8() {
    if (p >= end)
      fatal("metadata: truncated");
    return *p++;
  }
  uint64_t be(unsigned n) {
    uint64_t v = 0;
    for (unsigned k = 0; k < n; ++k)
      v = (v << 8) | u8();
    return v;
  }
  std::string str(uint64_t n) {
    if (uint64_t(end - p) < n)
      fatal("metadata: truncated string");
    std::string s(reinterpret_cast<const char *>(p), n);
    p += n;
    return s;
  }
  Mp value() {
    Mp v;
    const uint8_t t = u8();
    auto arr = [&](uint64_t n) {
      v.kind = Mp::Arr;
      for (uint64_t k = 0; k < n; ++k)
        v.a.push_back(value());
    };
    auto map = [&](uint64_t n) {
      v.kind = Mp::Map;
      for (uint64_t k = 0; k < n; ++k) {
        Mp key = value();
        Mp val = value();
        v.keys.push_back(key.s);
        v.vals.push_back(std::move(val));
      }
    };
    if (t <= 0x7f) {
      v.kind = Mp::Int;
      v.i = t;
    } else if (t >= 0xe0) {
      v.kind = Mp::Int;
      v.i = static_cast<uint64_t>(static_cast<int64_t>(static_cast<int8_t>(t)));
    } else if ((t & 0xe0) == 0xa0) {
      v.kind = Mp::Str;
      v.s = str(t & 0x1f);
    } else if ((t & 0xf0) == 0x90) {
      arr(t & 0x0f);
    } else if ((t & 0xf0) == 0x80) {
      map(t & 0x0f);
    } else {
      switch (t) {
      case 0xc0: break;
      case 0xc2: v.kind = Mp::Bool; v.i = 0; break;
      case 0xc3: v.kind = Mp::Bool; v.i = 1; break;
      case 0xcc: v.kind = Mp::Int; v.i = be(1); break;
      case 0xcd: v.kind = Mp::Int; v.i = be(2); break;
      case 0xce: v.kind = Mp::Int; v.i = be(4); break;
      case 0xcf: v.kind = Mp::Int; v.i = be(8); break;
      case 0xd0: v.kind = Mp::Int; v.i = uint64_t(int64_t(int8_t(be(1)))); break;
      case 0xd1: v.kind = Mp::Int; v.i = uint64_t(int64_t(int16_t(be(2)))); break;
      case 0xd2: v.kind = Mp::Int; v.i = uint64_t(int64_t(int32_t(be(4)))); break;
      case 0xd3: v.kind = Mp::Int; v.i = be(8); break;
      case 0xd9: v.kind = Mp::Str; v.s = str(be(1)); break;
      case 0xda: v.kind = Mp::Str; v.s = str(be(2)); break;
      case 0xdb: v.kind = Mp::Str; v.s = str(be(4)); break;
      case 0xdc: arr(be(2)); break;
      case 0xdd: arr(be(4)); break;
      case 0xde: map(be(2)); break;
      case 0xdf: map(be(4)); break;
      default: fatal("metadata: unsupported msgpack tag");
      }
    }
    return v;
  }
};

/// The root of the code object's NT_AMDGPU_METADATA note.
Mp metadata(const std::vector<uint8_t> &elf) {
  if (elf.size() < 64 || std::memcmp(elf.data(), "\x7f" "ELF", 4) != 0)
    fatal("code object is not an ELF file");
  const uint64_t shoff = le(&elf[0x28], 8);
  const unsigned shentsize = le(&elf[0x3a], 2), shnum = le(&elf[0x3c], 2);
  for (unsigned k = 0; k < shnum; ++k) {
    const uint8_t *sh = &elf[shoff + k * shentsize];
    if (le(sh + 4, 4) != 7) // SHT_NOTE
      continue;
    uint64_t off = le(sh + 0x18, 8);
    const uint64_t end = off + le(sh + 0x20, 8);
    while (off + 12 <= end) {
      const uint32_t namesz = le(&elf[off], 4), descsz = le(&elf[off + 4], 4),
                     type = le(&elf[off + 8], 4);
      const uint64_t name = off + 12, desc = name + ((namesz + 3) & ~3u);
      if (type == 32 && namesz >= 6 && std::memcmp(&elf[name], "AMDGPU", 6) == 0) {
        MpReader r{&elf[desc], &elf[desc] + descsz};
        return r.value();
      }
      off = desc + ((descsz + 3) & ~3u);
    }
  }
  fatal("no AMDGPU metadata note");
}

const Mp &kernel_md(const Mp &root, const std::string &name) {
  const Mp *ks = root.field("amdhsa.kernels");
  if (ks)
    for (const auto &k : ks->a)
      if (const Mp *n = k.field(".name"); n && n->s == name)
        return k;
  fatal("kernel " + name + " not in the metadata");
}

ihipModule_t *add_module(std::string artifact, std::vector<uint8_t> elf) {
  auto m = std::make_unique<ihipModule_t>();
  m->artifact = std::move(artifact);
  m->elf = std::move(elf);
  state().modules.push_back(std::move(m));
  return state().modules.back().get();
}

ihipModuleSymbol_t *add_symbol(ihipModule_t *m, std::string name) {
  auto s = std::make_unique<ihipModuleSymbol_t>();
  s->module = m;
  s->name = std::move(name);
  state().symbols.push_back(std::move(s));
  return state().symbols.back().get();
}

std::string self_exe() {
  char buf[4096];
  const ssize_t n = ::readlink("/proc/self/exe", buf, sizeof buf - 1);
  if (n <= 0)
    fatal("readlink /proc/self/exe");
  return std::string(buf, static_cast<size_t>(n));
}

std::string basename_of(const std::string &p) {
  const auto s = p.rfind('/');
  return s == std::string::npos ? p : p.substr(s + 1);
}

// ---- launch --------------------------------------------------------------------------------

std::string hex(const uint8_t *p, size_t n) {
  static const char *d = "0123456789abcdef";
  std::string s;
  s.reserve(2 * n);
  for (size_t i = 0; i < n; ++i) {
    s.push_back(d[p[i] >> 4]);
    s.push_back(d[p[i] & 15]);
  }
  return s;
}

void put_le(std::vector<uint8_t> &seg, uint64_t off, uint64_t size, uint64_t value) {
  for (uint64_t i = 0; i < size && off + i < seg.size(); ++i)
    seg[off + i] = static_cast<uint8_t>(value >> (8 * i));
}

void mkdirs(const std::string &p) {
  std::string cur;
  std::stringstream ss(p);
  std::string part;
  if (!p.empty() && p[0] == '/')
    cur = "/";
  while (std::getline(ss, part, '/')) {
    if (part.empty())
      continue;
    cur += part + "/";
    if (::mkdir(cur.c_str(), 0755) != 0 && errno != EEXIST)
      fatal("mkdir " + cur);
  }
}

void write_file(const std::string &path, const uint8_t *p, size_t n) {
  std::ofstream f(path, std::ios::binary);
  f.write(reinterpret_cast<const char *>(p), static_cast<std::streamsize>(n));
  if (!f)
    fatal("cannot write " + path);
}

/// One kernel launch: build the kernarg segment, write the spec, record it with kernelrec5 and
/// take the allocations after the dispatch into the shadows.
hipError_t launch(ihipModuleSymbol_t *fn, dim3 grid, dim3 block, size_t shared, void **args,
                  const uint32_t *cluster = nullptr) {
  State &st = state();
  const Mp root = metadata(fn->module->elf);
  const Mp &k = kernel_md(root, fn->name);
  const Mp *ks = k.field(".kernarg_segment_size");
  std::vector<uint8_t> kernarg(ks ? ks->i : 0, 0);
  // Work-item grid (HIP gives the grid in workgroups). The HIP runtime always dispatches three
  // dimensions (clr hip_module.cpp:637 `NDRangeContainer ndrange(3, ...)`), and its packet
  // carries the static plus the dynamic LDS (rocvirtual.cpp `ldsUsage`).
  const uint32_t g[3] = {grid.x * block.x, grid.y * block.y, grid.z * block.z};
  const uint32_t w[3] = {block.x, block.y, block.z};
  const uint32_t dims = 3;
  const Mp *gs = k.field(".group_segment_fixed_size");
  const Mp *ps = k.field(".private_segment_fixed_size");
  if (const Mp *al = k.field(".args")) {
    uint32_t explicit_index = 0;
    for (const auto &a : al->a) {
      const Mp *off = a.field(".offset"), *sz = a.field(".size"), *vk = a.field(".value_kind");
      if (!off || !sz || !vk)
        continue;
      const std::string &kind = vk->s;
      if (kind.rfind("hidden_", 0) != 0) {
        const uint8_t *src = static_cast<const uint8_t *>(args[explicit_index++]);
        for (uint64_t i = 0; i < sz->i && off->i + i < kernarg.size(); ++i)
          kernarg[off->i + i] = src[i];
        continue;
      }
      for (int d = 0; d < 3; ++d) {
        const std::string axis(1, static_cast<char>('x' + d));
        const uint32_t gd = d < static_cast<int>(dims) ? g[d] : 1;
        const uint32_t wd = d < static_cast<int>(dims) ? w[d] : 1;
        if (kind == "hidden_block_count_" + axis)
          put_le(kernarg, off->i, sz->i, wd == 0 ? 0 : (gd + wd - 1) / wd);
        else if (kind == "hidden_group_size_" + axis)
          put_le(kernarg, off->i, sz->i, wd);
        else if (kind == "hidden_remainder_" + axis)
          put_le(kernarg, off->i, sz->i, wd == 0 ? 0 : gd % wd);
      }
      if (kind == "hidden_grid_dims")
        put_le(kernarg, off->i, sz->i, dims);
      else if (kind == "hidden_dynamic_lds_size")
        put_le(kernarg, off->i, sz->i, shared);
    }
  }

  const std::string program = env("RJHIP_PROGRAM", basename_of(self_exe()).c_str());
  const std::string fixture = program + "#" + std::to_string(st.launches++);
  const std::string dir = env("RJHIP_OUT") + "/" + fixture;
  const std::string spec = dir + "/spec";
  mkdirs(spec);
  std::ostringstream s;
  s << "fixture " << fixture << "\n";
  s << "artifact " << fn->module->artifact << "\n";
  s << "kernel " << fn->name << "\n";
  s << "grid " << g[0] << " " << g[1] << " " << g[2] << "\n";
  s << "block " << w[0] << " " << w[1] << " " << w[2] << "\n";
  s << "dims " << dims << "\n";
  s << "group_segment " << (gs ? gs->i : 0) + shared << "\n";
  s << "private_segment " << (ps ? ps->i : 0) << "\n";
  if (cluster)
    s << "cluster " << cluster[0] << " " << cluster[1] << " " << cluster[2] << "\n";
  s << "kernarg 0x" << std::hex << kKernargAddr << std::dec << " " << hex(kernarg.data(), kernarg.size())
    << "\n";
  uint32_t r = 0;
  for (const auto &[addr, a] : st.heap) {
    const std::string file = "r" + std::to_string(r) + ".bin";
    write_file(spec + "/" + file, a.bytes.data(), a.bytes.size());
    s << "region buf" << r << " inout 0x" << std::hex << addr << std::dec << " " << a.bytes.size()
      << " " << file << "\n";
    ++r;
  }
  const std::string text = s.str();
  write_file(spec + "/spec.txt", reinterpret_cast<const uint8_t *>(text.data()), text.size());

  const std::string rec = dir + "/rec.json", fin = dir + "/final.bin";
  std::vector<std::string> argv = {env("RJHIP_RECORDER"), "--spec", spec, "--out", rec,
                                   "--final-out", fin, "--config", env("RJHIP_CONFIG"),
                                   "--corpus", env("RJHIP_CORPUS"), "--trace"};
  if (const std::string l = env("RJHIP_CONFIG_LABEL"); !l.empty()) {
    argv.push_back("--config-label");
    argv.push_back(l);
  }
  if (const std::string l = env("RJHIP_ARTIFACT_LABEL"); !l.empty() &&
      fn->module->artifact == self_exe()) {
    argv.push_back("--artifact-label");
    argv.push_back(l);
  }
  std::fflush(nullptr);
  const pid_t pid = ::fork();
  if (pid == 0) {
    // The recorder's diagnostics (rocjitsu warnings) go to the launch's own log.
    const int log = ::open((dir + "/recorder.log").c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0644);
    if (log >= 0) {
      ::dup2(log, 2);
      ::close(log);
    }
    std::vector<char *> cargv;
    for (auto &a : argv)
      cargv.push_back(a.data());
    cargv.push_back(nullptr);
    ::execv(cargv[0], cargv.data());
    std::_Exit(127);
  }
  int status = 0;
  if (pid < 0 || ::waitpid(pid, &status, 0) != pid || !WIFEXITED(status) ||
      WEXITSTATUS(status) != 0) {
    std::fprintf(stderr, "rjhip: recorder failed for %s (status %d)\n", fixture.c_str(), status);
    return hipErrorLaunchFailure;
  }
  // final.bin: (u64 addr, u64 size, bytes) per observed allocation.
  const std::vector<uint8_t> f = read_file(fin);
  for (size_t p = 0; p + 16 <= f.size();) {
    const uint64_t addr = le(&f[p], 8), size = le(&f[p + 8], 8);
    p += 16;
    Allocation *a = find(addr, size);
    if (!a || p + size > f.size())
      fatal("final.bin does not match the allocations");
    std::memcpy(a->bytes.data() + (addr - a->addr), &f[p], size);
    p += size;
  }
  return hipSuccess;
}

hipError_t set(hipError_t e) {
  if (e != hipSuccess)
    state().last = e;
  return e;
}

} // namespace

// ---- registration (clang's HIP host stubs) -------------------------------------------------

struct RjhipFatBinaryWrapper {
  unsigned int magic;
  unsigned int version;
  void *binary;
  void *unused;
};

extern "C" void **__hipRegisterFatBinary(const void *data) {
  const auto *w = static_cast<const RjhipFatBinaryWrapper *>(data);
  ihipModule_t *m = add_module(self_exe(), bundle_gfx1250(static_cast<const uint8_t *>(w->binary)));
  auto **handle = new void *[1];
  handle[0] = m;
  return handle;
}

extern "C" void __hipRegisterFunction(void **modules, const void *hostFunction,
                                      char *deviceFunction, const char *deviceName, unsigned int,
                                      void *, void *, void *, void *, int *) {
  auto *m = static_cast<ihipModule_t *>(modules[0]);
  state().functions[hostFunction] = add_symbol(m, deviceName ? deviceName : deviceFunction);
}

extern "C" void __hipRegisterVar(void **, void *, char *, const char *name, int, size_t, int, int) {
  fatal(std::string("device variables are not supported: ") + name);
}

extern "C" void __hipUnregisterFatBinary(void **) {}

extern "C" hipError_t __hipPushCallConfiguration(dim3 grid, dim3 block, size_t shared,
                                                 hipStream_t) {
  state().configs.push_back({grid, block, shared});
  return hipSuccess;
}

extern "C" hipError_t __hipPopCallConfiguration(dim3 *grid, dim3 *block, size_t *shared,
                                                hipStream_t *stream) {
  auto &c = state().configs;
  if (c.empty())
    return hipErrorInvalidConfiguration;
  *grid = c.back().grid;
  *block = c.back().block;
  *shared = c.back().shared;
  *stream = nullptr;
  c.pop_back();
  return hipSuccess;
}

// ---- the API -------------------------------------------------------------------------------

hipError_t hipLaunchKernel(const void *f, dim3 grid, dim3 block, void **args, size_t shared,
                           hipStream_t) {
  auto it = state().functions.find(f);
  if (it == state().functions.end())
    return set(hipErrorInvalidDeviceFunction);
  return set(launch(it->second, grid, block, shared, args));
}

/// hipLaunchKernelEx's C entry. The only attribute served is the cluster shape
/// (`hipLaunchAttributeClusterDimension` = 4 in the HIP headers that define it; its value is three
/// unsigned ints at the start of the value union, a layout the 7.2.3 headers already reserve).
hipError_t hipLaunchKernelExC(const hipLaunchConfig_t *config, const void *f, void **args) {
  auto it = state().functions.find(f);
  if (it == state().functions.end())
    return set(hipErrorInvalidDeviceFunction);
  uint32_t cluster[3] = {0, 0, 0};
  bool clustered = false;
  for (unsigned i = 0; i < config->numAttrs; ++i) {
    const hipLaunchAttribute &a = config->attrs[i];
    if (static_cast<int>(a.id) != 4)
      return set(hipErrorNotSupported);
    std::memcpy(cluster, &a.value, sizeof cluster);
    clustered = true;
  }
  return set(launch(it->second, config->gridDim, config->blockDim, config->dynamicSmemBytes, args,
                    clustered ? cluster : nullptr));
}

hipError_t hipModuleLoad(hipModule_t *module, const char *fname) {
  *module = add_module(fname, read_file(fname));
  return hipSuccess;
}

hipError_t hipModuleUnload(hipModule_t) { return hipSuccess; }

hipError_t hipModuleGetFunction(hipFunction_t *function, hipModule_t module, const char *kname) {
  const Mp root = metadata(module->elf);
  (void)kernel_md(root, kname);
  *function = add_symbol(module, kname);
  return hipSuccess;
}

hipError_t hipModuleLaunchKernel(hipFunction_t f, unsigned int gx, unsigned int gy,
                                 unsigned int gz, unsigned int bx, unsigned int by,
                                 unsigned int bz, unsigned int shared, hipStream_t,
                                 void **kernelParams, void **extra) {
  if (extra != nullptr)
    return set(hipErrorNotSupported);
  return set(launch(f, dim3(gx, gy, gz), dim3(bx, by, bz), shared, kernelParams));
}

hipError_t hipFuncSetAttribute(const void *, hipFuncAttribute, int) { return hipSuccess; }

hipError_t hipMalloc(void **ptr, size_t size) {
  State &st = state();
  const uint64_t n = size == 0 ? 1 : size;
  const uint64_t addr = st.next;
  if (addr + n > kHeapLimit)
    return set(hipErrorOutOfMemory);
  st.heap[addr] = Allocation{addr, std::vector<uint8_t>(n, 0)};
  st.next = (addr + n + kAlign - 1) / kAlign * kAlign + kAlign;
  *ptr = reinterpret_cast<void *>(addr);
  return hipSuccess;
}

hipError_t hipFree(void *ptr) {
  if (ptr == nullptr)
    return hipSuccess;
  return state().heap.erase(reinterpret_cast<uint64_t>(ptr)) ? hipSuccess
                                                              : set(hipErrorInvalidValue);
}

hipError_t hipMemcpy(void *dst, const void *src, size_t n, hipMemcpyKind) {
  uint8_t *d = static_cast<uint8_t *>(dst);
  const uint8_t *s = static_cast<const uint8_t *>(src);
  if (is_device(dst)) {
    Allocation *a = find(reinterpret_cast<uint64_t>(dst), n);
    if (!a)
      return set(hipErrorInvalidValue);
    d = a->bytes.data() + (reinterpret_cast<uint64_t>(dst) - a->addr);
  }
  if (is_device(src)) {
    Allocation *a = find(reinterpret_cast<uint64_t>(src), n);
    if (!a)
      return set(hipErrorInvalidValue);
    s = a->bytes.data() + (reinterpret_cast<uint64_t>(src) - a->addr);
  }
  std::memmove(d, s, n);
  return hipSuccess;
}

hipError_t hipMemset(void *dst, int value, size_t n) {
  Allocation *a = find(reinterpret_cast<uint64_t>(dst), n);
  if (!a)
    return set(hipErrorInvalidValue);
  std::memset(a->bytes.data() + (reinterpret_cast<uint64_t>(dst) - a->addr), value, n);
  return hipSuccess;
}

hipError_t hipGetLastError() {
  const hipError_t e = state().last;
  state().last = hipSuccess;
  return e;
}

const char *hipGetErrorString(hipError_t e) {
  switch (e) {
  case hipSuccess: return "hipSuccess";
  case hipErrorLaunchFailure: return "hipErrorLaunchFailure (rjhip: the recorder failed)";
  case hipErrorInvalidDeviceFunction: return "hipErrorInvalidDeviceFunction";
  case hipErrorOutOfMemory: return "hipErrorOutOfMemory";
  case hipErrorNotSupported: return "hipErrorNotSupported";
  default: return "rjhip error";
  }
}

hipError_t hipDeviceSynchronize() { return hipSuccess; }

hipError_t hipGetDeviceCount(int *count) {
  *count = 1;
  return hipSuccess;
}

hipError_t hipSetDevice(int device) { return device == 0 ? hipSuccess : set(hipErrorInvalidDevice); }

hipError_t hipGetDevicePropertiesR0600(hipDeviceProp_tR0600 *prop, int device) {
  if (device != 0)
    return set(hipErrorInvalidDevice);
  std::memset(prop, 0, sizeof *prop);
  std::snprintf(prop->name, sizeof prop->name, "rocjitsu gfx1250 (rjhip)");
  std::snprintf(prop->gcnArchName, sizeof prop->gcnArchName, "gfx1250");
  prop->warpSize = 32;
  return hipSuccess;
}

hipError_t hipEventCreate(hipEvent_t *event) {
  *event = new ihipEvent_t;
  return hipSuccess;
}
hipError_t hipEventDestroy(hipEvent_t event) {
  delete event;
  return hipSuccess;
}
hipError_t hipEventRecord(hipEvent_t, hipStream_t) { return hipSuccess; }
hipError_t hipEventSynchronize(hipEvent_t) { return hipSuccess; }
hipError_t hipEventElapsedTime(float *ms, hipEvent_t, hipEvent_t) {
  *ms = 0.0f;
  return hipSuccess;
}
