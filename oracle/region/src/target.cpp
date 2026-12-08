// Copyright (c) 2026 Advanced Micro Devices, Inc.
// SPDX-License-Identifier: MIT

#include "target.h"

#include "rocjitsu/code/amdgpu_elf.h"
#include "rocjitsu/isa/decoder.h"
#include "rocjitsu/isa/target_registry.h"

#include <array>

namespace rocjitsu::kernel_equiv {
namespace {

/// Architectural traits of an ISA family that the registry does not describe.
struct FamilyTraits {
  IsaFamily arch;
  unsigned major;
  bool unified_vgprs;
  unsigned default_wave_size;
  bool wave32_supported;
  bool wave64_supported;
};

constexpr std::array kFamilies = std::to_array<FamilyTraits>({
    {IsaFamily::Cdna1, 9, false, 64, false, true},
    {IsaFamily::Cdna2, 9, true, 64, false, true},
    {IsaFamily::Cdna3, 9, true, 64, false, true},
    {IsaFamily::Cdna4, 9, true, 64, false, true},
    {IsaFamily::Rdna1, 10, false, 32, true, true},
    {IsaFamily::Rdna2, 10, false, 32, true, true},
    {IsaFamily::Rdna3, 11, false, 32, true, true},
    {IsaFamily::Rdna3_5, 11, false, 32, true, true},
    {IsaFamily::Rdna4, 12, false, 32, true, true},
    {IsaFamily::Cdna5, 12, false, 32, true, false},
});

const FamilyTraits *family(IsaFamily arch) {
  for (const FamilyTraits &traits : kFamilies)
    if (traits.arch == arch)
      return &traits;
  return nullptr;
}

/// The family has an executable provider in this image's registry.
bool executable(IsaFamily arch) {
  const IsaTargetDescriptor *descriptor = default_isa_target_registry().find(arch);
  return descriptor && descriptor->supports_execution;
}

constexpr uint32_t kMaxMachine = EF_AMDGPU_MACH;

} // namespace

std::optional<Target> target_by_elf_mach(uint32_t mach) {
  mach &= EF_AMDGPU_MACH;
  const IsaFamily arch = arch_for_elf_mach(mach);
  const FamilyTraits *traits = family(arch);
  if (!traits || !executable(arch))
    return std::nullopt;
  Target target;
  target.name = elf_mach_name(mach);
  target.arch = arch;
  const IsaTargetBinding *gpu = default_isa_target_registry().find_target_by_elf_machine(mach);
  target.gpu = gpu ? gpu->public_id : ROCJITSU_CODE_TARGET_INVALID;
  target.wave_size = traits->default_wave_size;
  target.major = traits->major;
  target.unified_vgprs = traits->unified_vgprs;
  return target;
}

std::optional<Target> target_by_name(std::string_view name) {
  for (uint32_t mach = 1; mach <= kMaxMachine; ++mach)
    if (arch_for_elf_mach(mach) != IsaFamily::Invalid && name == elf_mach_name(mach))
      return target_by_elf_mach(mach);
  // An ISA family ID or alias of the registry: the family's representative processor.
  if (const IsaTargetDescriptor *descriptor = default_isa_target_registry().find(name))
    return target_by_elf_mach(elf_mach_for_arch(descriptor->family));
  return std::nullopt;
}

std::optional<Target> with_wave_size(Target target, unsigned wave_size) {
  const FamilyTraits *traits = family(target.arch);
  if (!traits || (wave_size == 32 && !traits->wave32_supported) ||
      (wave_size == 64 && !traits->wave64_supported) || (wave_size != 32 && wave_size != 64))
    return std::nullopt;
  target.wave_size = wave_size;
  return target;
}

std::optional<Target> parse_target(std::string_view text) {
  const size_t colon = text.find(':');
  auto target = target_by_name(text.substr(0, colon));
  if (!target || colon == std::string_view::npos)
    return target;
  const std::string_view wave = text.substr(colon + 1);
  if (wave == "w32" || wave == "wave32")
    return with_wave_size(*target, 32);
  if (wave == "w64" || wave == "wave64")
    return with_wave_size(*target, 64);
  return std::nullopt;
}

std::string supported_targets() {
  std::string names;
  for (uint32_t mach = 1; mach <= kMaxMachine; ++mach)
    if (target_by_elf_mach(mach))
      names += (names.empty() ? "" : ",") + std::string(elf_mach_name(mach));
  return names;
}

std::unique_ptr<Decoder> make_decoder(const Target &target) {
  const IsaTargetRegistry &registry = default_isa_target_registry();
  return target.gpu != ROCJITSU_CODE_TARGET_INVALID ? Decoder::create(registry, target.gpu)
                                                    : Decoder::create(registry, target.arch);
}

} // namespace rocjitsu::kernel_equiv
