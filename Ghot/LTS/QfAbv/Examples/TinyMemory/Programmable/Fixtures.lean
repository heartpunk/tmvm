import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Runner

/-!
Programmable TinyMemory fixtures.

These fixtures encode the old fixed TinyMemory behavior as ordinary `.tm` source
and check it through the programmable assembler, loader, and runner. This module
does not import the old fixed TinyMemory transition system.
-/

namespace Ghot
namespace LTS
namespace QfAbv

open _root_.Ghot.QfAbv

namespace Examples
namespace TinyMemory
namespace Programmable
namespace Fixtures

open Loader Runner

/-- Source equivalent of the old fixed TinyMemory behavior, now written as a
normal programmable TinyMemory program. The final HALT is explicit so tests do
not rely on zero-memory fallthrough. -/
def fixedBehaviorSource : String :=
  String.intercalate "\n"
    [ "LB   x2, 0(x1)"
    , "BEQ  x2, x0, halt"
    , "ADDI x2, x2, 1"
    , "SB   x2, 0(x1)"
    , "halt:"
    , "HALT"
    ]

def fixedBehaviorBytes : List Byte :=
  [ lbOpcode, 2#8, 1#8, 0#8
  , beqOpcode, 2#8, 0#8, 12#8
  , addiOpcode, 2#8, 2#8, 1#8
  , sbOpcode, 2#8, 1#8, 0#8
  , haltOpcode, 0#8, 0#8, 0#8
  ]

def codeBase : Addr := 0x100#32

def haltPc : Addr := codeBase + 16#32

def branchPc : Addr := codeBase + 4#32

def defaultMaxSteps : Nat := 16

structure Fixture where
  name : String
  regs : List RegOverride := []
  data : List DataOverride := []
  entry? : Option Addr := none
  maxSteps : Nat := defaultMaxSteps
  expectedSteps : Nat
  expectedX1 : Nat
  expectedX2 : Nat
  expectedMem : List (Addr × Byte)

/-- The fixed behavior source assembles to exact primitive bytes, including an
explicit HALT record and current-pc BEQ offset `halt - branch = 16 - 4 = 12`. -/
example : Asm.resultEq (Asm.assembleProgram fixedBehaviorSource) (.ok fixedBehaviorBytes) = true := by
  native_decide

def runFixture (fixture : Fixture) : RunOutcome :=
  runSource fixedBehaviorSource
    { base := codeBase, regs := fixture.regs, data := fixture.data, entry? := fixture.entry? }
    fixture.maxSteps

def memMatches (mem : Mem) : List (Addr × Byte) → Bool
  | [] => true
  | (addr, expected) :: rest => decide (mem addr = expected) && memMatches mem rest

def fixturePasses (fixture : Fixture) : Bool :=
  match runFixture fixture with
  | .halted steps final =>
      steps = fixture.expectedSteps &&
      (readReg (configRegs final) 1#3).toNat = fixture.expectedX1 &&
      (readReg (configRegs final) 2#3).toNat = fixture.expectedX2 &&
      memMatches (configMem final) fixture.expectedMem
  | _ => false

def fixtures : List Fixture :=
  [ { name := "zero-load"
      regs := [{ reg := 1#3, value := 3#32 }]
      data := []
      expectedSteps := 3
      expectedX1 := 3
      expectedX2 := 0
      expectedMem := [] }
  , { name := "nonzero-load-store"
      regs := [{ reg := 1#3, value := 3#32 }]
      data := [{ addr := 3#32, value := 41#8 }]
      expectedSteps := 5
      expectedX1 := 3
      expectedX2 := 42
      expectedMem := [(3#32, 42#8)] }
  , { name := "wraparound-store"
      regs := [{ reg := 1#3, value := 3#32 }]
      data := [{ addr := 3#32, value := 255#8 }]
      expectedSteps := 5
      expectedX1 := 3
      expectedX2 := 256
      expectedMem := [(3#32, 0#8)] }
  , { name := "address-variation"
      regs := [{ reg := 1#3, value := 20#32 }]
      data := [{ addr := 20#32, value := 7#8 }, { addr := 21#32, value := 9#8 }]
      expectedSteps := 5
      expectedX1 := 20
      expectedX2 := 8
      expectedMem := [(20#32, 8#8), (21#32, 9#8)] }
  , { name := "load-overwrites-initial"
      regs := [{ reg := 1#3, value := 3#32 }, { reg := 2#3, value := 99#32 }]
      data := []
      expectedSteps := 3
      expectedX1 := 3
      expectedX2 := 0
      expectedMem := [] }
  , { name := "start-halt"
      regs := [{ reg := 1#3, value := 4#32 }, { reg := 2#3, value := 17#32 }]
      data := [{ addr := 4#32, value := 88#8 }]
      entry? := some haltPc
      expectedSteps := 1
      expectedX1 := 4
      expectedX2 := 17
      expectedMem := [(4#32, 88#8)] }
  , { name := "start-branch-zero"
      regs := [{ reg := 1#3, value := 5#32 }, { reg := 2#3, value := 0#32 }]
      data := [{ addr := 5#32, value := 12#8 }]
      entry? := some branchPc
      expectedSteps := 2
      expectedX1 := 5
      expectedX2 := 0
      expectedMem := [(5#32, 12#8)] }
  , { name := "start-branch-nonzero"
      regs := [{ reg := 1#3, value := 5#32 }, { reg := 2#3, value := 7#32 }]
      data := [{ addr := 5#32, value := 12#8 }]
      entry? := some branchPc
      expectedSteps := 4
      expectedX1 := 5
      expectedX2 := 8
      expectedMem := [(5#32, 8#8)] }
  ]

example : fixtures.map (fun f => (f.name, fixturePasses f)) =
    [ ("zero-load", true)
    , ("nonzero-load-store", true)
    , ("wraparound-store", true)
    , ("address-variation", true)
    , ("load-overwrites-initial", true)
    , ("start-halt", true)
    , ("start-branch-zero", true)
    , ("start-branch-nonzero", true)
    ] := by
  native_decide

/-- The wraparound fixture intentionally checks stored byte `low8(x2)` rather
than old 8-bit full-register equality: `x2 = 256` while memory stores `0`. -/
example : fixturePasses
    { name := "wraparound-store"
      regs := [{ reg := 1#3, value := 3#32 }]
      data := [{ addr := 3#32, value := 255#8 }]
      expectedSteps := 5
      expectedX1 := 3
      expectedX2 := 256
      expectedMem := [(3#32, 0#8)] } = true := by
  native_decide

/- TODO theorem shape: prove a small summary theorem for the fixed behavior
program stating that zero-loaded `x2` reaches HALT without storing, while
nonzero byte `b` reaches HALT with `x2 = zeroExtend8to32 b + 1` and memory at
`x1` updated to `low8 x2`. Current commit keeps this as executable fixture
coverage rather than a proof. -/

end Fixtures
end Programmable
end TinyMemory
end Examples

end QfAbv
end LTS
end Ghot
