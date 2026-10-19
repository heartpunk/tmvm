import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.Resolve
import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Encoding.Program

/-!
Whole-program composition for the programmable TinyMemory assembler.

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

def parseProgram (source : String) : Except AsmError (List PrimitiveInstruction) := do
  let (labels, instrs) ← collectLines (splitOnChar source '\n') 1 0 [] []
  resolveInstructions labels instrs

/-- Backwards-compatible name from the primitive-only slice. This now accepts
labels but still assembles only primitive instructions. -/
def parsePrimitiveProgram (source : String) : Except AsmError (List PrimitiveInstruction) :=
  parseProgram source

def encodeProgram (program : List PrimitiveInstruction) : List Byte :=
  Encoding.Program.encode program

def assembleProgram (source : String) : Except AsmError (List Byte) := do
  let program ← parseProgram source
  .ok (encodeProgram program)

def assemblePrimitiveProgram (source : String) : Except AsmError (List Byte) :=
  assembleProgram source

end Asm
end Programmable
end TinyMemory
end Examples
end QfAbv
end LTS
end Ghot
