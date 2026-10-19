import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.Spec.Instruction

/-!
Independent source-line semantics for the programmable TinyMemory assembler.
-/

namespace Ghot
namespace LTS
namespace QfAbv
namespace Examples
namespace TinyMemory
namespace Programmable
namespace Asm
namespace Spec

def CommentMarker (c : Char) : Prop :=
  c = '#' \/ c = ';'

inductive CommentStripDenotes : List Char -> List Char -> Prop where
  | nil : CommentStripDenotes [] []
  | comment {marker : Char} {rest : List Char}
      (markerDenotes : CommentMarker marker) :
      CommentStripDenotes (marker :: rest) []
  | text {c : Char} {rest stripped : List Char}
      (notMarker : Not (CommentMarker c))
      (tail : CommentStripDenotes rest stripped) :
      CommentStripDenotes (c :: rest) (c :: stripped)

inductive NormalizedLineDenotes (source normalized : String) : Prop where
  | intro {stripped : List Char}
      (comment : CommentStripDenotes source.toList stripped)
      (normalized_eq : normalized = (String.ofList stripped).trimAscii.toString) :
      NormalizedLineDenotes source normalized

inductive LineTextDenotes : String -> ParsedLine -> Prop where
  | blank {source normalized : String}
      (line : NormalizedLineDenotes source normalized)
      (empty : normalized = "") :
      LineTextDenotes source { label? := none, instr? := none }
  | instruction {source normalized instructionText : String}
      {instr : ParsedInstruction}
      (line : NormalizedLineDenotes source normalized)
      (split : splitOnChar normalized ':' = [instructionText])
      (instruction : InstructionTextDenotes instructionText instr) :
      LineTextDenotes source { label? := none, instr? := some instr }
  | labelOnly {source normalized labelText restText label rest : String}
      (line : NormalizedLineDenotes source normalized)
      (split : splitOnChar normalized ':' = [labelText, restText])
      (label_eq : label = normalizeToken labelText)
      (labelDenotes : LabelTokenDenotes label label)
      (rest_eq : rest = normalizeToken restText)
      (restEmpty : rest = "") :
      LineTextDenotes source { label? := some label, instr? := none }
  | labeledInstruction
      {source normalized labelText restText label rest : String}
      {instr : ParsedInstruction}
      (line : NormalizedLineDenotes source normalized)
      (split : splitOnChar normalized ':' = [labelText, restText])
      (label_eq : label = normalizeToken labelText)
      (labelDenotes : LabelTokenDenotes label label)
      (rest_eq : rest = normalizeToken restText)
      (instruction : InstructionTextDenotes rest instr) :
      LineTextDenotes source { label? := some label, instr? := some instr }

end Spec
end Asm
end Programmable
end TinyMemory
end Examples
end QfAbv
end LTS
end Ghot
