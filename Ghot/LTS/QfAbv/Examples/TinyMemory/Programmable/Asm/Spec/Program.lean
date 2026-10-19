import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.Spec.Lowering

/-!
Independent whole-source semantics for the programmable TinyMemory assembler.
-/

namespace Ghot
namespace LTS
namespace QfAbv
namespace Examples
namespace TinyMemory
namespace Programmable
namespace Asm
namespace Spec

open Encoding

/-- A parsed source line paired with its one-based position in the source text. -/
structure NumberedParsedLine where
  sourceLine : Nat
  parsedLine : ParsedLine

/-- Enumerates parsed source lines without erasing their source positions. -/
inductive SourceLinesEnumerated :
    List ParsedLine -> Nat -> List NumberedParsedLine -> Prop where
  | nil {sourceLine : Nat} : SourceLinesEnumerated [] sourceLine []
  | cons {line : ParsedLine} {rest : List ParsedLine} {sourceLine : Nat}
      {numbered : List NumberedParsedLine}
      (tail : SourceLinesEnumerated rest (sourceLine + 1) numbered) :
      SourceLinesEnumerated (line :: rest) sourceLine
        ({ sourceLine := sourceLine, parsedLine := line } :: numbered)

theorem sourceLinesEnumerated_exists (lines : List ParsedLine)
    (sourceLine : Nat) :
    exists numbered, SourceLinesEnumerated lines sourceLine numbered := by
  induction lines generalizing sourceLine with
  | nil => exact ⟨[], .nil⟩
  | cons line rest ih =>
      obtain ⟨numbered, tail⟩ := ih (sourceLine + 1)
      exact ⟨{ sourceLine := sourceLine, parsedLine := line } :: numbered,
        .cons tail⟩

inductive SourceOccurrences :
    List ParsedLine -> Nat -> Nat -> List (String × Nat) ->
      List (Nat × ParsedInstruction) -> List (String × Nat) ->
        List (Nat × ParsedInstruction) -> Prop where
  | nil {sourceLine pc : Nat} {labels : List (String × Nat)}
      {located : List (Nat × ParsedInstruction)} :
      SourceOccurrences [] sourceLine pc labels located labels located
  | blank {rest : List ParsedLine} {sourceLine pc : Nat}
      {labels outLabels : List (String × Nat)}
      {located outLocated : List (Nat × ParsedInstruction)}
      (tail : SourceOccurrences rest (sourceLine + 1) pc labels located
        outLabels outLocated) :
      SourceOccurrences ({ label? := none, instr? := none } :: rest)
        sourceLine pc labels located outLabels outLocated
  | instruction {rest : List ParsedLine} {sourceLine pc : Nat}
      {labels outLabels : List (String × Nat)}
      {located outLocated : List (Nat × ParsedInstruction)}
      {instr : ParsedInstruction}
      (tail : SourceOccurrences rest (sourceLine + 1) (pc + instructionBytes)
        labels (located ++ [(pc, instr)]) outLabels outLocated) :
      SourceOccurrences ({ label? := none, instr? := some instr } :: rest)
        sourceLine pc labels located outLabels outLocated
  | labelOnly {rest : List ParsedLine} {sourceLine pc : Nat}
      {labels outLabels : List (String × Nat)}
      {located outLocated : List (Nat × ParsedInstruction)} {label : String}
      (absent : LabelAbsent label labels)
      (tail : SourceOccurrences rest (sourceLine + 1) pc
        (labels ++ [(label, pc)]) located outLabels outLocated) :
      SourceOccurrences ({ label? := some label, instr? := none } :: rest)
        sourceLine pc labels located outLabels outLocated
  | labeledInstruction
      {rest : List ParsedLine} {sourceLine pc : Nat}
      {labels outLabels : List (String × Nat)}
      {located outLocated : List (Nat × ParsedInstruction)}
      {label : String} {instr : ParsedInstruction}
      (absent : LabelAbsent label labels)
      (tail : SourceOccurrences rest (sourceLine + 1) (pc + instructionBytes)
        (labels ++ [(label, pc)]) (located ++ [(pc, instr)])
        outLabels outLocated) :
      SourceOccurrences ({ label? := some label, instr? := some instr } :: rest)
        sourceLine pc labels located outLabels outLocated

def SourceOccurrencesAtZero (semanticLines : List ParsedLine)
    (labels : List (String × Nat))
    (located : List (Nat × ParsedInstruction)) : Prop :=
  SourceOccurrences semanticLines 1 0 [] [] labels located

inductive SourceProgramDenotes (source : String)
    (program : List PrimitiveInstruction) : Prop where
  | intro {sourceLines : List String} {semanticLines : List ParsedLine}
      {labels : List (String × Nat)}
      {located : List (Nat × ParsedInstruction)}
      {numberedLines : List NumberedParsedLine}
      (split : sourceLines = splitOnChar source '\n')
      (lines : ListDenotes LineTextDenotes sourceLines semanticLines)
      (labelsUnique : labels.Pairwise (fun a b => a.1 ≠ b.1))
      (occurrence : SourceOccurrencesAtZero semanticLines labels located)
      (numbered : SourceLinesEnumerated semanticLines 1 numberedLines)
      (lowering : LocatedProgramLowers labels located program)
      (sameLength : located.length = program.length) :
      SourceProgramDenotes source program

/-- Whole-source denotation exposes the one-based source position of every
parsed line, including blank and label-only lines. -/
theorem SourceProgramDenotes.hasNumberedSourceLines
    (h : SourceProgramDenotes source program) :
    exists sourceLines semanticLines numberedLines,
      sourceLines = splitOnChar source '\n' /\
      ListDenotes LineTextDenotes sourceLines semanticLines /\
      SourceLinesEnumerated semanticLines 1 numberedLines := by
  cases h with
  | intro split lines labelsUnique occurrence numbered lowering sameLength =>
      exact ⟨_, _, _, split, lines, numbered⟩

end Spec
end Asm
end Programmable
end TinyMemory
end Examples
end QfAbv
end LTS
end Ghot
