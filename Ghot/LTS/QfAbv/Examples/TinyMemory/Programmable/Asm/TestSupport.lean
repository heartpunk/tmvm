import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.Program

/-!
Compatibility helpers used by programmable TinyMemory assembler audits.

This module is part of the compatibility-preserving split of the programmable
TinyMemory assembler. Public declarations remain in the existing
`Programmable.Asm` namespace.
-/

namespace Ghot
namespace LTS
namespace QfAbv
namespace Examples
namespace TinyMemory
namespace Programmable
namespace Asm

open Encoding

/-- Boolean equality helper for executable checks over `Except`; Lean core does
not provide a `DecidableEq` instance for `Except`. -/
def resultEq [DecidableEq α] (actual expected : Except AsmError α) : Bool :=
  match actual, expected with
  | .ok a, .ok b => decide (a = b)
  | .error a, .error b => decide (a = b)
  | _, _ => false

def parseRegOption (s : String) : Option RegIndex :=
  match parseReg s with
  | .ok idx => some idx
  | .error _ => none


end Asm
end Programmable
end TinyMemory
end Examples
end QfAbv
end LTS
end Ghot
