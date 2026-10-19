import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.Spec.Line

/-!
Independent label-collection and address-accounting semantics.
-/

namespace Ghot
namespace LTS
namespace QfAbv
namespace Examples
namespace TinyMemory
namespace Programmable
namespace Asm
namespace Spec

def LabelAbsent (name : String) (labels : List (String × Nat)) : Prop :=
  forall candidate addr, (candidate, addr) ∈ labels -> candidate ≠ name

inductive CollectLinesDenotes :
    List String -> Nat -> Nat -> List (String × Nat) ->
      List (Nat × ParsedInstruction) -> List (String × Nat) ->
        List (Nat × ParsedInstruction) -> Prop where
  | nil {sourceLine pc : Nat} {labels : List (String × Nat)}
      {instrs : List (Nat × ParsedInstruction)} :
      CollectLinesDenotes [] sourceLine pc labels instrs labels instrs
  | blank {line : String} {rest : List String} {sourceLine pc : Nat}
      {labels outLabels : List (String × Nat)}
      {instrs outInstrs : List (Nat × ParsedInstruction)}
      (lineDenotes : LineTextDenotes line { label? := none, instr? := none })
      (tail : CollectLinesDenotes rest (sourceLine + 1) pc labels instrs
        outLabels outInstrs) :
      CollectLinesDenotes (line :: rest) sourceLine pc labels instrs
        outLabels outInstrs
  | instruction {line : String} {rest : List String} {sourceLine pc : Nat}
      {labels outLabels : List (String × Nat)}
      {instrs outInstrs : List (Nat × ParsedInstruction)}
      {instr : ParsedInstruction}
      (lineDenotes : LineTextDenotes line { label? := none, instr? := some instr })
      (tail : CollectLinesDenotes rest (sourceLine + 1) (pc + instructionBytes)
        labels (instrs ++ [(pc, instr)]) outLabels outInstrs) :
      CollectLinesDenotes (line :: rest) sourceLine pc labels instrs
        outLabels outInstrs
  | labelOnly {line : String} {rest : List String} {sourceLine pc : Nat}
      {labels outLabels : List (String × Nat)}
      {instrs outInstrs : List (Nat × ParsedInstruction)} {label : String}
      (lineDenotes : LineTextDenotes line { label? := some label, instr? := none })
      (absent : LabelAbsent label labels)
      (tail : CollectLinesDenotes rest (sourceLine + 1) pc
        (labels ++ [(label, pc)]) instrs outLabels outInstrs) :
      CollectLinesDenotes (line :: rest) sourceLine pc labels instrs
        outLabels outInstrs
  | labeledInstruction
      {line : String} {rest : List String} {sourceLine pc : Nat}
      {labels outLabels : List (String × Nat)}
      {instrs outInstrs : List (Nat × ParsedInstruction)}
      {label : String} {instr : ParsedInstruction}
      (lineDenotes : LineTextDenotes line
        { label? := some label, instr? := some instr })
      (absent : LabelAbsent label labels)
      (tail : CollectLinesDenotes rest (sourceLine + 1) (pc + instructionBytes)
        (labels ++ [(label, pc)]) (instrs ++ [(pc, instr)])
        outLabels outInstrs) :
      CollectLinesDenotes (line :: rest) sourceLine pc labels instrs
        outLabels outInstrs

end Spec
end Asm
end Programmable
end TinyMemory
end Examples
end QfAbv
end LTS
end Ghot
