// SPDX-License-Identifier: MIT
#include "model.h"

#include <algorithm>
#include <cstring>

namespace regionrec5 {

using namespace rocjitsu::amdgpu;

std::vector<PageRun> page_runs() {
  return {
      {kCodePc, 1, "rx"},
      {kTba, 1, "rx"},
      {kTma, 1, "r"},
      {kGlobalBase, kHolePage, "rw"},
      {kGlobalBase + (kHolePage + 1) * kPage, kReadOnlyPage - kHolePage - 1, "rw"},
      {kGlobalBase + kReadOnlyPage * kPage, 1, "r"},
      {kGlobalBase + (kReadOnlyPage + 1) * kPage, kGlobalPages - kReadOnlyPage - 1, "rw"},
      {kScratchBase, kScratchPages, "rw"},
  };
}

std::string outcome_name(VmAccessOutcome o) {
  switch (o) {
  case VmAccessOutcome::Complete:
    return "complete";
  case VmAccessOutcome::Unavailable:
    return "unavailable";
  case VmAccessOutcome::Faulted:
    return "faulted";
  case VmAccessOutcome::Malformed:
    return "malformed";
  case VmAccessOutcome::Revoked:
    return "revoked";
  }
  return "unknown";
}

std::string access_kind_name(VmAccessKind k) {
  switch (k) {
  case VmAccessKind::Read:
    return "read";
  case VmAccessKind::Write:
    return "write";
  case VmAccessKind::Execute:
    return "execute";
  case VmAccessKind::Atomic:
    return "atomic";
  }
  return "unknown";
}

namespace {
BackingAccess make_access(const char *op, uint64_t addr, uint32_t size) {
  BackingAccess a;
  a.op = op;
  a.addr = addr;
  a.size = size;
  return a;
}
} // namespace

RegionModel::RegionModel(uint64_t seed, const MemSetup &setup, const std::vector<uint32_t> &code,
                         const std::vector<uint32_t> &handler)
    : seed_(seed), setup_(setup), code_(code), handler_(handler), runs_(page_runs()) {}

bool RegionModel::is_code_page(uint64_t page) {
  return page == kCodePc || page == kTba || page == kTma;
}

const PageRun *RegionModel::run_of(uint64_t addr) const {
  for (const PageRun &r : runs_)
    if (addr >= r.base && addr - r.base < uint64_t{r.pages} * kPage)
      return &r;
  return nullptr;
}

bool RegionModel::in_bounds(uint64_t addr, std::size_t size) const {
  for (std::size_t i = 0; i < size; ++i)
    if (!run_of(addr + i))
      return false;
  return size != 0;
}

uint8_t RegionModel::initial_byte(uint64_t addr) const {
  const uint64_t page = addr & ~(kPage - 1);
  if (is_code_page(page)) {
    uint32_t w = kSNop;
    if (page == kCodePc && (addr - kCodePc) / 4 < code_.size())
      w = code_[(addr - kCodePc) / 4];
    else if (page == kTba && (addr - kTba) / 4 < handler_.size())
      w = handler_[(addr - kTba) / 4];
    return static_cast<uint8_t>(w >> (8 * (addr & 3)));
  }
  auto it = setup_.init.upper_bound(addr);
  if (it != setup_.init.begin()) {
    --it;
    if (addr - it->first < it->second.size())
      return it->second[addr - it->first];
  }
  return mem_background(seed_, addr);
}

RegionModel::Page &RegionModel::page(uint64_t addr) {
  const uint64_t base = addr & ~(kPage - 1);
  auto it = pages_.find(base);
  if (it != pages_.end())
    return it->second;
  Page p;
  for (uint64_t i = 0; i < kPage; ++i)
    p.bytes[i] = initial_byte(base + i);
  return pages_.emplace(base, p).first->second;
}

std::map<uint64_t, std::array<uint8_t, kPage>> RegionModel::data_pages() const {
  std::map<uint64_t, std::array<uint8_t, kPage>> out;
  for (const auto &[base, p] : pages_)
    if (!is_code_page(base))
      out.emplace(base, p.bytes);
  return out;
}

VmTranslationResult RegionModel::translate(uint64_t address, std::size_t size,
                                        VmAccessKind access) const {
  (void)size;
  const PageRun *r = run_of(address);
  if (!r) {
    const_cast<RegionModel *>(this)->translation_faults++;
    return {.outcome = VmAccessOutcome::Faulted, .translation = {}};
  }
  const std::string perm = r->perm;
  VmPermissions p{.readable = perm.find('r') != std::string::npos,
                  .writable = perm.find('w') != std::string::npos,
                  .executable = perm.find('x') != std::string::npos};
  if (!p.allows(access)) {
    const_cast<RegionModel *>(this)->translation_faults++;
    return {.outcome = VmAccessOutcome::Faulted, .translation = {}};
  }
  const uint64_t page_end = (address & ~(kPage - 1)) + kPage;
  return {.outcome = VmAccessOutcome::Complete,
          .translation = {.domain = VmMemoryDomain::Local,
                          .address = address,
                          .contiguous_bytes = page_end - address,
                          .mtype = Mtype::RW,
                          .permissions = p}};
}

std::optional<VmAccessOutcome> RegionModel::next_scripted(BackingAccess &a, uint64_t addr) {
  (void)addr;
  const unsigned idx = data_index_++;
  auto it = setup_.script.find(idx);
  if (it == setup_.script.end())
    return std::nullopt;
  a.injected = true;
  if (it->second == "unavailable")
    return VmAccessOutcome::Unavailable;
  return VmAccessOutcome::Faulted;
}

void RegionModel::push(BackingAccess a) {
  if (counters)
    a.counters = counters();
  log.push_back(std::move(a));
}

VmAccessOutcome RegionModel::read(VmMemoryDomain domain, uint64_t address,
                               std::span<std::byte> bytes) {
  return read_for_access(domain, address, bytes, VmAccessKind::Read);
}

VmAccessOutcome RegionModel::read_for_access(VmMemoryDomain, uint64_t address,
                                          std::span<std::byte> bytes, VmAccessKind access) {
  if (is_code_page(address & ~(kPage - 1)) && !bytes.empty() &&
      is_code_page((address + bytes.size() - 1) & ~(kPage - 1))) {
    ++fetches;
    for (std::size_t i = 0; i < bytes.size(); ++i)
      bytes[i] = std::byte{page(address + i).bytes[(address + i) & (kPage - 1)]};
    return VmAccessOutcome::Complete;
  }
  BackingAccess a = make_access("read", address, static_cast<uint32_t>(bytes.size()));
  a.kind = access_kind_name(access);
  VmAccessOutcome o = VmAccessOutcome::Complete;
  if (!in_bounds(address, bytes.size()))
    o = VmAccessOutcome::Faulted;
  else if (auto s = next_scripted(a, address))
    o = *s;
  if (o == VmAccessOutcome::Complete) {
    a.data.resize(bytes.size());
    for (std::size_t i = 0; i < bytes.size(); ++i) {
      a.data[i] = page(address + i).bytes[(address + i) & (kPage - 1)];
      bytes[i] = std::byte{a.data[i]};
    }
  }
  a.outcome = outcome_name(o);
  push(std::move(a));
  return o;
}

VmAccessOutcome RegionModel::write(VmMemoryDomain, uint64_t address,
                                std::span<const std::byte> bytes) {
  BackingAccess a = make_access("write", address, static_cast<uint32_t>(bytes.size()));
  a.data.resize(bytes.size());
  for (std::size_t i = 0; i < bytes.size(); ++i)
    a.data[i] = static_cast<uint8_t>(bytes[i]);
  VmAccessOutcome o = VmAccessOutcome::Complete;
  if (!in_bounds(address, bytes.size()))
    o = VmAccessOutcome::Faulted;
  else if (auto s = next_scripted(a, address))
    o = *s;
  if (o == VmAccessOutcome::Complete)
    for (std::size_t i = 0; i < bytes.size(); ++i)
      page(address + i).bytes[(address + i) & (kPage - 1)] = a.data[i];
  a.outcome = outcome_name(o);
  push(std::move(a));
  return o;
}

namespace {
uint64_t load_le(const std::vector<uint8_t> &b) {
  uint64_t v = 0;
  for (std::size_t i = 0; i < b.size() && i < 8; ++i)
    v |= uint64_t{b[i]} << (8 * i);
  return v;
}
std::vector<uint8_t> le_bytes(uint64_t v, uint32_t width) {
  std::vector<uint8_t> b(width);
  for (uint32_t i = 0; i < width; ++i)
    b[i] = static_cast<uint8_t>(v >> (8 * i));
  return b;
}
} // namespace

AtomicLoadResult RegionModel::atomic_load(VmMemoryDomain, uint64_t address, uint32_t width) {
  BackingAccess a = make_access("atomic_load", address, width);
  VmAccessOutcome o = VmAccessOutcome::Complete;
  if (width == 0 || width > 8 || address % width || !in_bounds(address, width))
    o = VmAccessOutcome::Faulted;
  else if (auto s = next_scripted(a, address))
    o = *s;
  uint64_t v = 0;
  if (o == VmAccessOutcome::Complete) {
    for (uint32_t i = 0; i < width; ++i)
      a.data.push_back(page(address + i).bytes[(address + i) & (kPage - 1)]);
    v = load_le(a.data);
  }
  a.outcome = outcome_name(o);
  push(std::move(a));
  return {.outcome = o, .value = v};
}

VmAccessOutcome RegionModel::atomic_store(VmMemoryDomain, uint64_t address, uint32_t width,
                                       uint64_t value) {
  BackingAccess a = make_access("atomic_store", address, width);
  a.data2 = le_bytes(value, width);
  VmAccessOutcome o = VmAccessOutcome::Complete;
  if (width == 0 || width > 8 || address % width || !in_bounds(address, width))
    o = VmAccessOutcome::Faulted;
  else if (auto s = next_scripted(a, address))
    o = *s;
  if (o == VmAccessOutcome::Complete)
    for (uint32_t i = 0; i < width; ++i) {
      uint8_t &b = page(address + i).bytes[(address + i) & (kPage - 1)];
      a.data.push_back(b);
      b = a.data2[i];
    }
  a.outcome = outcome_name(o);
  push(std::move(a));
  return o;
}

AtomicCompareExchangeResult RegionModel::compare_exchange(VmMemoryDomain, uint64_t address,
                                                       uint32_t width, uint64_t expected,
                                                       uint64_t desired) {
  BackingAccess a = make_access("cmpxchg", address, width);
  a.expected = expected;
  a.data2 = le_bytes(desired, width);
  VmAccessOutcome o = VmAccessOutcome::Complete;
  if (width == 0 || width > 8 || address % width || !in_bounds(address, width))
    o = VmAccessOutcome::Faulted;
  else if (auto s = next_scripted(a, address))
    o = *s;
  uint64_t observed = 0;
  bool exchanged = false;
  if (o == VmAccessOutcome::Complete) {
    for (uint32_t i = 0; i < width; ++i)
      a.data.push_back(page(address + i).bytes[(address + i) & (kPage - 1)]);
    observed = load_le(a.data);
    const uint64_t mask = width == 8 ? ~uint64_t{0} : (uint64_t{1} << (8 * width)) - 1;
    exchanged = (observed & mask) == (expected & mask);
    if (exchanged)
      for (uint32_t i = 0; i < width; ++i)
        page(address + i).bytes[(address + i) & (kPage - 1)] = a.data2[i];
  }
  a.exchanged = exchanged;
  a.outcome = outcome_name(o);
  push(std::move(a));
  return {.outcome = o, .observed = observed, .exchanged = exchanged};
}

VmAccessOutcome RegionModel::atomic_modify(VmMemoryDomain, uint64_t address, uint32_t width,
                                        const AtomicMutation &mutation) {
  BackingAccess a = make_access("atomic_modify", address, width);
  VmAccessOutcome o = VmAccessOutcome::Complete;
  if (width == 0 || width > 8 || address % width || !in_bounds(address, width) || !mutation)
    o = VmAccessOutcome::Faulted;
  else if (auto s = next_scripted(a, address))
    o = *s;
  if (o == VmAccessOutcome::Complete) {
    std::vector<std::byte> buf(width);
    for (uint32_t i = 0; i < width; ++i) {
      a.data.push_back(page(address + i).bytes[(address + i) & (kPage - 1)]);
      buf[i] = std::byte{a.data.back()};
    }
    mutation(std::span<std::byte>(buf));
    for (uint32_t i = 0; i < width; ++i) {
      a.data2.push_back(static_cast<uint8_t>(buf[i]));
      page(address + i).bytes[(address + i) & (kPage - 1)] = a.data2.back();
    }
  }
  a.outcome = outcome_name(o);
  push(std::move(a));
  return o;
}

} // namespace regionrec5
