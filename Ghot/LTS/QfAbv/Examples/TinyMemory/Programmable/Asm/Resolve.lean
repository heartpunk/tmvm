import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.Parser

/-!
Label collection, relocation, and pseudo lowering for the programmable TinyMemory assembler.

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

/-- Public branch-lowering helper used by tests and later assembler code. -/
def lowerBranchOffset (label : String) (pc target : Nat) : Except AsmError Byte :=
  if target % instructionBytes = 0 then
    let delta : Int := Int.ofNat target - Int.ofNat pc
    if (-128 : Int) ≤ delta ∧ delta ≤ 127 then
      .ok (BitVec.ofInt byteWidth delta)
    else
      .error (.branchOffsetOutOfRange label delta)
  else
    .error (.misalignedBranchTarget label target)

/-- Public GOTO label-lowering helper. Like BEQ labels, GOTO labels are relative
to the current instruction pc, not the fallthrough pc. -/
def lowerGotoOffset (label : String) (pc target : Nat) : Except AsmError (BitVec 24) :=
  if target % instructionBytes = 0 then
    let delta : Int := Int.ofNat target - Int.ofNat pc
    if (-8388608 : Int) ≤ delta ∧ delta ≤ 8388607 then
      .ok (BitVec.ofInt 24 delta)
    else
      .error (.gotoOffsetOutOfRange label delta)
  else
    .error (.misalignedBranchTarget label target)

def lookupLabel : List (String × Nat) → String → Except AsmError Nat
  | [], name => .error (.missingLabel name)
  | (candidate, addr) :: rest, name =>
      if candidate = name then .ok addr else lookupLabel rest name

def parsedToPrimitive (labels : List (String × Nat)) (pc : Nat)
    (instr : ParsedInstruction) : Except AsmError PrimitiveInstruction :=
  match instr with
  | .halt => .ok .halt
  | .addi rd rs1 imm8 => .ok (.addi rd rs1 imm8)
  | .add rd rs1 rs2 => .ok (.add rd rs1 rs2)
  | .lb rd rs1 off8 => .ok (.lb rd rs1 off8)
  | .sb rs2 rs1 off8 => .ok (.sb rs2 rs1 off8)
  | .beq rs1 rs2 target =>
      match target with
      | .raw off8 => .ok (.beq rs1 rs2 off8)
      | .label name => do
          let targetAddr ← lookupLabel labels name
          let off8 ← lowerBranchOffset name pc targetAddr
          .ok (.beq rs1 rs2 off8)
  | .goto target =>
      match target with
      | .raw off24 => .ok (.goto off24)
      | .label name => do
          let targetAddr ← lookupLabel labels name
          let off24 ← lowerGotoOffset name pc targetAddr
          .ok (.goto off24)
  | .slli rd rs1 shamt8 => .ok (.slli rd rs1 shamt8)
  | .srli rd rs1 shamt8 => .ok (.srli rd rs1 shamt8)
  | .srai rd rs1 shamt8 => .ok (.srai rd rs1 shamt8)
  | .mul rd rs1 rs2 => .ok (.mul rd rs1 rs2)
  | .li rd imm8 => .ok (.addi rd x0 imm8)
  | .mov rd rs => .ok (.addi rd rs 0#8)
  | .beqz rs target =>
      match target with
      | .raw off8 => .ok (.beq rs x0 off8)
      | .label name => do
          let targetAddr ← lookupLabel labels name
          let off8 ← lowerBranchOffset name pc targetAddr
          .ok (.beq rs x0 off8)
  | .jmp target =>
      match target with
      | .raw off8 => .ok (.beq x0 x0 off8)
      | .label name => do
          let targetAddr ← lookupLabel labels name
          let off8 ← lowerBranchOffset name pc targetAddr
          .ok (.beq x0 x0 off8)

def labelExists (name : String) : List (String × Nat) → Bool
  | [] => false
  | (candidate, _) :: rest => if candidate = name then true else labelExists name rest

def collectLines : List String → Nat → Nat → List (String × Nat) →
    List (Nat × ParsedInstruction) → Except AsmError (List (String × Nat) × List (Nat × ParsedInstruction))
  | [], _, _, labels, instrs => .ok (labels, instrs)
  | line :: rest, sourceLine, pc, labels, instrs => do
      let parsed ← parseLine line
      let labels ←
        match parsed.label? with
        | none => .ok labels
        | some label =>
            if labelExists label labels then .error (.duplicateLabel label)
            else .ok (labels ++ [(label, pc)])
      match parsed.instr? with
      | none => collectLines rest (sourceLine + 1) pc labels instrs
      | some instr =>
          collectLines rest (sourceLine + 1) (pc + instructionBytes) labels
            (instrs ++ [(pc, instr)])

def resolveInstructions (labels : List (String × Nat)) :
    List (Nat × ParsedInstruction) → Except AsmError (List PrimitiveInstruction)
  | [] => .ok []
  | (pc, instr) :: rest => do
      let p ← parsedToPrimitive labels pc instr
      let tail ← resolveInstructions labels rest
      .ok (p :: tail)


end Asm
end Programmable
end TinyMemory
end Examples
end QfAbv
end LTS
end Ghot
