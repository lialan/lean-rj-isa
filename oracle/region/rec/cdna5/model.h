// SPDX-License-Identifier: MIT
/// @file model.h
/// @brief The wave's address space: a sparse identity VM over seeded pages that logs every
/// backing access (the RegionExecutor MemoryModel pattern, at the GpuVm translator/backing
/// boundary instead of the plugin hook).
///
/// A copy of the gfx950 region recorder's RegionModel (oracle/region/rec/model.h, itself the O1
/// memory recorder's MemModel with the trap handler at kTba) over the gfx1250 layout; its kTba page
/// holds the case's trap-handler words (then s_nop) instead of s_nop only.
///
/// Translation is the identity with 4 KiB pages (contiguous_bytes ends at the page end, so a
/// page-crossing request reaches the backing as one access per page). Mapped pages carry the
/// permissions of page_runs(); every other address faults. A page is materialized from the
/// memory background plus the case's overrides on its first backing access; the final bytes of
/// the materialized pages are the record's final memory image. `script` injects Unavailable or
/// Faulted responses at given data-access indices.
#pragma once

#include "rec.h"

#include "rocjitsu/vm/amdgpu/gpu_vm.h"

#include <array>
#include <functional>
#include <map>
#include <memory>
#include <string>
#include <vector>

namespace regionrec5 {

struct BackingAccess {
  std::string op; ///< read write atomic_load atomic_store cmpxchg atomic_modify
  std::string kind; ///< VmAccessKind of a read (read execute atomic), "" otherwise
  uint64_t addr = 0;
  uint32_t size = 0;
  std::string outcome; ///< complete unavailable faulted malformed revoked
  bool injected = false;
  std::vector<uint8_t> data;  ///< read: bytes returned; write: bytes written; atomics: old
  std::vector<uint8_t> data2; ///< atomics: new / desired; cmpxchg: expected in `expected`
  uint64_t expected = 0;
  bool exchanged = false;
  std::array<uint8_t, 2> counters{}; ///< vmcnt, lgkmcnt of the wave at the access
};

struct VmFault {
  uint64_t addr = 0;
  std::string kind;
};

std::string outcome_name(rocjitsu::amdgpu::VmAccessOutcome o);
std::string access_kind_name(rocjitsu::amdgpu::VmAccessKind k);

class RegionModel final : public rocjitsu::amdgpu::AddressSpaceTranslator,
                       public rocjitsu::amdgpu::PhysicalMemoryAccess {
public:
  RegionModel(uint64_t seed, const MemSetup &setup, const std::vector<uint32_t> &code,
              const std::vector<uint32_t> &handler);

  // AddressSpaceTranslator
  [[nodiscard]] rocjitsu::amdgpu::VmTranslationResult
  translate(uint64_t address, std::size_t size,
            rocjitsu::amdgpu::VmAccessKind access) const override;

  // PhysicalMemoryAccess
  [[nodiscard]] rocjitsu::amdgpu::VmAccessOutcome
  read(rocjitsu::amdgpu::VmMemoryDomain domain, uint64_t address,
       std::span<std::byte> bytes) override;
  [[nodiscard]] rocjitsu::amdgpu::VmAccessOutcome
  read_for_access(rocjitsu::amdgpu::VmMemoryDomain domain, uint64_t address,
                  std::span<std::byte> bytes, rocjitsu::amdgpu::VmAccessKind access) override;
  [[nodiscard]] rocjitsu::amdgpu::VmAccessOutcome
  write(rocjitsu::amdgpu::VmMemoryDomain domain, uint64_t address,
        std::span<const std::byte> bytes) override;
  [[nodiscard]] rocjitsu::amdgpu::AtomicLoadResult
  atomic_load(rocjitsu::amdgpu::VmMemoryDomain domain, uint64_t address, uint32_t width) override;
  [[nodiscard]] rocjitsu::amdgpu::VmAccessOutcome
  atomic_store(rocjitsu::amdgpu::VmMemoryDomain domain, uint64_t address, uint32_t width,
               uint64_t value) override;
  [[nodiscard]] rocjitsu::amdgpu::AtomicCompareExchangeResult
  compare_exchange(rocjitsu::amdgpu::VmMemoryDomain domain, uint64_t address, uint32_t width,
                   uint64_t expected, uint64_t desired) override;
  [[nodiscard]] rocjitsu::amdgpu::VmAccessOutcome
  atomic_modify(rocjitsu::amdgpu::VmMemoryDomain domain, uint64_t address, uint32_t width,
                const AtomicMutation &mutation) override;

  /// Wave counters (vmcnt, lgkmcnt) at an access; set by the harness.
  std::function<std::array<uint8_t, 2>()> counters;
  /// Data accesses in completion order (code fetches excluded, counted in `fetches`).
  std::vector<BackingAccess> log;
  std::vector<VmFault> faults; ///< fault reporter calls
  unsigned fetches = 0;
  unsigned translation_faults = 0;

  /// Materialized pages (page base -> bytes), code pages excluded.
  [[nodiscard]] std::map<uint64_t, std::array<uint8_t, kPage>> data_pages() const;
  /// The pre-image byte at @p addr (background + overrides + code words).
  [[nodiscard]] uint8_t initial_byte(uint64_t addr) const;
  [[nodiscard]] static bool is_code_page(uint64_t page);

private:
  struct Page {
    std::array<uint8_t, kPage> bytes;
  };
  [[nodiscard]] const PageRun *run_of(uint64_t addr) const;
  Page &page(uint64_t addr);
  /// Script decision for the next data access; nullopt = complete normally.
  std::optional<rocjitsu::amdgpu::VmAccessOutcome> next_scripted(BackingAccess &a, uint64_t addr);
  void push(BackingAccess a);
  [[nodiscard]] bool in_bounds(uint64_t addr, std::size_t size) const;

  uint64_t seed_;
  MemSetup setup_;
  std::vector<uint32_t> code_;
  std::vector<uint32_t> handler_;
  std::vector<PageRun> runs_;
  std::map<uint64_t, Page> pages_;
  unsigned data_index_ = 0;
};

} // namespace regionrec5
