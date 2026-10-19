import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.Spec.Tokens

/-!
Independent instruction-surface and primitive-field denotations.

The relations enumerate the current textual and encoded instruction language.
They do not invoke the executable parser, resolver, or encoder as their meaning.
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

inductive PrimitiveFieldsDenote : PrimitiveInstruction -> InstrBytes -> Prop where
  | halt : PrimitiveFieldsDenote .halt
      { op := haltOpcode, a := 0#8, b := 0#8, c := 0#8 }
  | addi (rd rs1 : RegIndex) (imm8 : Byte) :
      PrimitiveFieldsDenote (.addi rd rs1 imm8)
        { op := addiOpcode, a := regIndexByte rd,
          b := regIndexByte rs1, c := imm8 }
  | add (rd rs1 rs2 : RegIndex) :
      PrimitiveFieldsDenote (.add rd rs1 rs2)
        { op := addOpcode, a := regIndexByte rd,
          b := regIndexByte rs1, c := regIndexByte rs2 }
  | lb (rd rs1 : RegIndex) (off8 : Byte) :
      PrimitiveFieldsDenote (.lb rd rs1 off8)
        { op := lbOpcode, a := regIndexByte rd,
          b := regIndexByte rs1, c := off8 }
  | sb (rs2 rs1 : RegIndex) (off8 : Byte) :
      PrimitiveFieldsDenote (.sb rs2 rs1 off8)
        { op := sbOpcode, a := regIndexByte rs2,
          b := regIndexByte rs1, c := off8 }
  | beq (rs1 rs2 : RegIndex) (off8 : Byte) :
      PrimitiveFieldsDenote (.beq rs1 rs2 off8)
        { op := beqOpcode, a := regIndexByte rs1,
          b := regIndexByte rs2, c := off8 }
  | goto (off24 : BitVec 24) :
      PrimitiveFieldsDenote (.goto off24)
        { op := gotoOpcode, a := off24Lo off24,
          b := off24Mid off24, c := off24Hi off24 }
  | slli (rd rs1 : RegIndex) (shamt8 : Byte) :
      PrimitiveFieldsDenote (.slli rd rs1 shamt8)
        { op := slliOpcode, a := regIndexByte rd,
          b := regIndexByte rs1, c := shamt8 }
  | srli (rd rs1 : RegIndex) (shamt8 : Byte) :
      PrimitiveFieldsDenote (.srli rd rs1 shamt8)
        { op := srliOpcode, a := regIndexByte rd,
          b := regIndexByte rs1, c := shamt8 }
  | srai (rd rs1 : RegIndex) (shamt8 : Byte) :
      PrimitiveFieldsDenote (.srai rd rs1 shamt8)
        { op := sraiOpcode, a := regIndexByte rd,
          b := regIndexByte rs1, c := shamt8 }
  | mul (rd rs1 rs2 : RegIndex) :
      PrimitiveFieldsDenote (.mul rd rs1 rs2)
        { op := mulOpcode, a := regIndexByte rd,
          b := regIndexByte rs1, c := regIndexByte rs2 }

inductive InstructionOperandsDenote :
    String -> List String -> ParsedInstruction -> Prop where
  | halt : InstructionOperandsDenote "HALT" [] .halt
  | addi {rdText rs1Text immText : String} {rd rs1 : RegIndex} {imm8 : Byte}
      (hrd : RegisterTokenDenotes (normalizeToken rdText) rd)
      (hrs1 : RegisterTokenDenotes (normalizeToken rs1Text) rs1)
      (himm : SignedByteTokenDenotes (normalizeToken immText) imm8) :
      InstructionOperandsDenote "ADDI" [rdText, rs1Text, immText]
        (.addi rd rs1 imm8)
  | add {rdText rs1Text rs2Text : String} {rd rs1 rs2 : RegIndex}
      (hrd : RegisterTokenDenotes (normalizeToken rdText) rd)
      (hrs1 : RegisterTokenDenotes (normalizeToken rs1Text) rs1)
      (hrs2 : RegisterTokenDenotes (normalizeToken rs2Text) rs2) :
      InstructionOperandsDenote "ADD" [rdText, rs1Text, rs2Text]
        (.add rd rs1 rs2)
  | lb {rdText memText : String} {rd rs1 : RegIndex} {off8 : Byte}
      (hrd : RegisterTokenDenotes (normalizeToken rdText) rd)
      (hmem : MemoryTokenDenotes (normalizeToken memText) rs1 off8) :
      InstructionOperandsDenote "LB" [rdText, memText] (.lb rd rs1 off8)
  | sb {rs2Text memText : String} {rs2 rs1 : RegIndex} {off8 : Byte}
      (hrs2 : RegisterTokenDenotes (normalizeToken rs2Text) rs2)
      (hmem : MemoryTokenDenotes (normalizeToken memText) rs1 off8) :
      InstructionOperandsDenote "SB" [rs2Text, memText] (.sb rs2 rs1 off8)
  | beq {rs1Text rs2Text targetText : String} {rs1 rs2 : RegIndex}
      {target : BranchOperand}
      (hrs1 : RegisterTokenDenotes (normalizeToken rs1Text) rs1)
      (hrs2 : RegisterTokenDenotes (normalizeToken rs2Text) rs2)
      (htarget : BranchOperandTokenDenotes (normalizeToken targetText) target) :
      InstructionOperandsDenote "BEQ" [rs1Text, rs2Text, targetText]
        (.beq rs1 rs2 target)
  | goto {targetText : String} {target : GotoOperand}
      (htarget : GotoOperandTokenDenotes (normalizeToken targetText) target) :
      InstructionOperandsDenote "GOTO" [targetText] (.goto target)
  | slli {rdText rs1Text shamtText : String} {rd rs1 : RegIndex}
      {shamt8 : Byte}
      (hrd : RegisterTokenDenotes (normalizeToken rdText) rd)
      (hrs1 : RegisterTokenDenotes (normalizeToken rs1Text) rs1)
      (hshamt : RawByteTokenDenotes (normalizeToken shamtText) shamt8) :
      InstructionOperandsDenote "SLLI" [rdText, rs1Text, shamtText]
        (.slli rd rs1 shamt8)
  | srli {rdText rs1Text shamtText : String} {rd rs1 : RegIndex}
      {shamt8 : Byte}
      (hrd : RegisterTokenDenotes (normalizeToken rdText) rd)
      (hrs1 : RegisterTokenDenotes (normalizeToken rs1Text) rs1)
      (hshamt : RawByteTokenDenotes (normalizeToken shamtText) shamt8) :
      InstructionOperandsDenote "SRLI" [rdText, rs1Text, shamtText]
        (.srli rd rs1 shamt8)
  | srai {rdText rs1Text shamtText : String} {rd rs1 : RegIndex}
      {shamt8 : Byte}
      (hrd : RegisterTokenDenotes (normalizeToken rdText) rd)
      (hrs1 : RegisterTokenDenotes (normalizeToken rs1Text) rs1)
      (hshamt : RawByteTokenDenotes (normalizeToken shamtText) shamt8) :
      InstructionOperandsDenote "SRAI" [rdText, rs1Text, shamtText]
        (.srai rd rs1 shamt8)
  | mul {rdText rs1Text rs2Text : String} {rd rs1 rs2 : RegIndex}
      (hrd : RegisterTokenDenotes (normalizeToken rdText) rd)
      (hrs1 : RegisterTokenDenotes (normalizeToken rs1Text) rs1)
      (hrs2 : RegisterTokenDenotes (normalizeToken rs2Text) rs2) :
      InstructionOperandsDenote "MUL" [rdText, rs1Text, rs2Text]
        (.mul rd rs1 rs2)
  | li {rdText immText : String} {rd : RegIndex} {imm8 : Byte}
      (hrd : RegisterTokenDenotes (normalizeToken rdText) rd)
      (himm : SignedByteTokenDenotes (normalizeToken immText) imm8) :
      InstructionOperandsDenote "LI" [rdText, immText] (.li rd imm8)
  | mov {rdText rsText : String} {rd rs : RegIndex}
      (hrd : RegisterTokenDenotes (normalizeToken rdText) rd)
      (hrs : RegisterTokenDenotes (normalizeToken rsText) rs) :
      InstructionOperandsDenote "MOV" [rdText, rsText] (.mov rd rs)
  | beqz {rsText targetText : String} {rs : RegIndex}
      {target : BranchOperand}
      (hrs : RegisterTokenDenotes (normalizeToken rsText) rs)
      (htarget : BranchOperandTokenDenotes (normalizeToken targetText) target) :
      InstructionOperandsDenote "BEQZ" [rsText, targetText]
        (.beqz rs target)
  | jmp {targetText : String} {target : BranchOperand}
      (htarget : BranchOperandTokenDenotes (normalizeToken targetText) target) :
      InstructionOperandsDenote "JMP" [targetText] (.jmp target)

inductive MnemonicSplitDenotes : String -> String -> String -> Prop where
  | terminal {chars : List Char}
      (hne : chars != [])
      (hchars : forall c, c ∈ chars -> Not (AsciiWhitespace c)) :
      MnemonicSplitDenotes
        (String.ofList chars) (String.ofList chars) ""
  | separated {prefixChars : List Char} {separator : Char} {suffix : List Char}
      (hne : prefixChars != [])
      (hprefix : forall c, c ∈ prefixChars -> Not (AsciiWhitespace c))
      (hseparator : AsciiWhitespace separator) :
      MnemonicSplitDenotes
        (String.ofList (prefixChars ++ (separator :: suffix)))
        (String.ofList prefixChars)
        (String.ofList suffix).trimAscii.toString

  | empty :
      MnemonicSplitDenotes "" "" ""
  | leading {separator : Char} {suffix : List Char}
      (whitespace : AsciiWhitespace separator) :
      MnemonicSplitDenotes (String.ofList (separator :: suffix)) ""
        (String.ofList suffix).trimAscii.toString

inductive OperandSplitDenotes : String -> List String -> Prop where
  | empty : OperandSplitDenotes "" []
  | nonempty {rest : String} {raw operands : List String}
      (hne : rest != "")
      (hsplit : raw = splitOnChar rest ',')
      (htrim : ListDenotes
        (fun source target => target = source.trimAscii.toString)
        raw operands) :
      OperandSplitDenotes rest operands

inductive InstructionTextDenotes (text : String)
    (instr : ParsedInstruction) : Prop where
  | intro {normalized mnemonic rest : String} {operands : List String}
      (normalized_eq : normalized = text.trimAscii.toString)
      (mnemonicSplit : MnemonicSplitDenotes normalized mnemonic rest)
      (operandSplit : OperandSplitDenotes rest operands)
      (instruction : InstructionOperandsDenote mnemonic operands instr) :
      InstructionTextDenotes text instr

theorem primitiveFields_encode (p : PrimitiveInstruction) :
    PrimitiveFieldsDenote p (encodePrimitive p) := by
  cases p <;> constructor

end Spec
end Asm
end Programmable
end TinyMemory
end Examples
end QfAbv
end LTS
end Ghot
