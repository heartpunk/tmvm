import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.Spec.Collect

/-!
Independent label lookup, relocation, and pseudo-instruction lowering semantics.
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

inductive LabelLookupDenotes : List (String × Nat) -> String -> Nat -> Prop where
  | head {name : String} {addr : Nat} {rest : List (String × Nat)} :
      LabelLookupDenotes ((name, addr) :: rest) name addr
  | tail {candidate name : String} {addr target : Nat}
      {rest : List (String × Nat)}
      (different : candidate ≠ name)
      (lookup : LabelLookupDenotes rest name target) :
      LabelLookupDenotes ((candidate, addr) :: rest) name target

inductive BranchOffsetDenotes (label : String) (pc target : Nat) : Byte -> Prop where
  | intro
      (aligned : target % instructionBytes = 0)
      (lower : (-128 : Int) <= Int.ofNat target - Int.ofNat pc)
      (upper : Int.ofNat target - Int.ofNat pc <= 127) :
      BranchOffsetDenotes label pc target
        (BitVec.ofInt byteWidth (Int.ofNat target - Int.ofNat pc))

inductive GotoOffsetDenotes (label : String) (pc target : Nat) : BitVec 24 -> Prop where
  | intro
      (aligned : target % instructionBytes = 0)
      (lower : (-8388608 : Int) <= Int.ofNat target - Int.ofNat pc)
      (upper : Int.ofNat target - Int.ofNat pc <= 8388607) :
      GotoOffsetDenotes label pc target
        (BitVec.ofInt 24 (Int.ofNat target - Int.ofNat pc))

def RelocationNoWrap (pc target : Nat) : Prop :=
  pc < 2 ^ 32 /\ target < 2 ^ 32

inductive BranchOperandLoweringDenotes
    (labels : List (String × Nat)) (pc : Nat) : BranchOperand -> Byte -> Prop where
  | raw {offset : Byte} :
      BranchOperandLoweringDenotes labels pc (.raw offset) offset
  | label {name : String} {target : Nat} {offset : Byte}
      (lookup : LabelLookupDenotes labels name target)
      (relocation : BranchOffsetDenotes name pc target offset) :
      BranchOperandLoweringDenotes labels pc (.label name) offset

inductive GotoOperandLoweringDenotes
    (labels : List (String × Nat)) (pc : Nat) : GotoOperand -> BitVec 24 -> Prop where
  | raw {offset : BitVec 24} :
      GotoOperandLoweringDenotes labels pc (.raw offset) offset
  | label {name : String} {target : Nat} {offset : BitVec 24}
      (lookup : LabelLookupDenotes labels name target)
      (relocation : GotoOffsetDenotes name pc target offset) :
      GotoOperandLoweringDenotes labels pc (.label name) offset

inductive ParsedToPrimitiveDenotes
    (labels : List (String × Nat)) (pc : Nat) :
    ParsedInstruction -> PrimitiveInstruction -> Prop where
  | halt : ParsedToPrimitiveDenotes labels pc ParsedInstruction.halt
      PrimitiveInstruction.halt
  | addi (rd rs1 : RegIndex) (imm8 : Byte) :
      ParsedToPrimitiveDenotes labels pc (ParsedInstruction.addi rd rs1 imm8)
        (PrimitiveInstruction.addi rd rs1 imm8)
  | add (rd rs1 rs2 : RegIndex) :
      ParsedToPrimitiveDenotes labels pc (ParsedInstruction.add rd rs1 rs2)
        (PrimitiveInstruction.add rd rs1 rs2)
  | lb (rd rs1 : RegIndex) (off8 : Byte) :
      ParsedToPrimitiveDenotes labels pc (ParsedInstruction.lb rd rs1 off8)
        (PrimitiveInstruction.lb rd rs1 off8)
  | sb (rs2 rs1 : RegIndex) (off8 : Byte) :
      ParsedToPrimitiveDenotes labels pc (ParsedInstruction.sb rs2 rs1 off8)
        (PrimitiveInstruction.sb rs2 rs1 off8)
  | beq {rs1 rs2 : RegIndex} {target : BranchOperand} {off8 : Byte}
      (lowering : BranchOperandLoweringDenotes labels pc target off8) :
      ParsedToPrimitiveDenotes labels pc (ParsedInstruction.beq rs1 rs2 target)
        (PrimitiveInstruction.beq rs1 rs2 off8)
  | goto {target : GotoOperand} {off24 : BitVec 24}
      (lowering : GotoOperandLoweringDenotes labels pc target off24) :
      ParsedToPrimitiveDenotes labels pc (ParsedInstruction.goto target)
        (PrimitiveInstruction.goto off24)
  | slli (rd rs1 : RegIndex) (shamt8 : Byte) :
      ParsedToPrimitiveDenotes labels pc (ParsedInstruction.slli rd rs1 shamt8)
        (PrimitiveInstruction.slli rd rs1 shamt8)
  | srli (rd rs1 : RegIndex) (shamt8 : Byte) :
      ParsedToPrimitiveDenotes labels pc (ParsedInstruction.srli rd rs1 shamt8)
        (PrimitiveInstruction.srli rd rs1 shamt8)
  | srai (rd rs1 : RegIndex) (shamt8 : Byte) :
      ParsedToPrimitiveDenotes labels pc (ParsedInstruction.srai rd rs1 shamt8)
        (PrimitiveInstruction.srai rd rs1 shamt8)
  | mul (rd rs1 rs2 : RegIndex) :
      ParsedToPrimitiveDenotes labels pc (ParsedInstruction.mul rd rs1 rs2)
        (PrimitiveInstruction.mul rd rs1 rs2)
  | li (rd : RegIndex) (imm8 : Byte) :
      ParsedToPrimitiveDenotes labels pc (ParsedInstruction.li rd imm8)
        (PrimitiveInstruction.addi rd x0 imm8)
  | mov (rd rs : RegIndex) :
      ParsedToPrimitiveDenotes labels pc (ParsedInstruction.mov rd rs)
        (PrimitiveInstruction.addi rd rs 0#8)
  | beqz {rs : RegIndex} {target : BranchOperand} {off8 : Byte}
      (lowering : BranchOperandLoweringDenotes labels pc target off8) :
      ParsedToPrimitiveDenotes labels pc (ParsedInstruction.beqz rs target)
        (PrimitiveInstruction.beq rs x0 off8)
  | jmp {target : BranchOperand} {off8 : Byte}
      (lowering : BranchOperandLoweringDenotes labels pc target off8) :
      ParsedToPrimitiveDenotes labels pc (ParsedInstruction.jmp target)
        (PrimitiveInstruction.beq x0 x0 off8)

inductive LocatedProgramLowers (labels : List (String × Nat)) :
    List (Nat × ParsedInstruction) -> List PrimitiveInstruction -> Prop where
  | nil : LocatedProgramLowers labels [] []
  | cons {pc : Nat} {parsed : ParsedInstruction} {primitive : PrimitiveInstruction}
      {located : List (Nat × ParsedInstruction)}
      {program : List PrimitiveInstruction}
      (head : ParsedToPrimitiveDenotes labels pc parsed primitive)
      (tail : LocatedProgramLowers labels located program) :
      LocatedProgramLowers labels ((pc, parsed) :: located) (primitive :: program)

end Spec
end Asm
end Programmable
end TinyMemory
end Examples
end QfAbv
end LTS
end Ghot
