-- SPDX-License-Identifier: MIT
import RjIsa.Launch.Bytes
import RjIsa.Launch.Elf
import RjIsa.Launch.Metadata
import RjIsa.Launch.Descriptor
import RjIsa.Launch.Inputs
import RjIsa.Launch.Image
import RjIsa.Launch.Dispatch

/-!
# Kernel launch (`docs/launch.md`)

From a code object and launch inputs to the initial wave states and memory image rocjitsu's
command processor produces before the first instruction: loader (`Elf`, `Metadata`,
`Descriptor`, `Image`), inputs and kernarg (`Inputs`), and dispatch (`Dispatch`). The entry point
is `RjIsa.Launch.launch`.
-/
