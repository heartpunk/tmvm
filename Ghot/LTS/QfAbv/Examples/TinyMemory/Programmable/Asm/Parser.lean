import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.ParseFields

/-!
Instruction and line parsing for the programmable TinyMemory assembler.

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

def parseInstructionText (text : String) : Except AsmError ParsedInstruction :=
  let normalized := trimAsciiString text
  let (mnemonic, rest) := splitMnemonic normalized
  let operands := if rest.isEmpty then [] else splitOperands rest
  match mnemonic with
  | "HALT" =>
      match operands with
      | [] => .ok .halt
      | _ => .error (.badOperandCount mnemonic)
  | "ADDI" =>
      match operands with
      | [rd, rs1, imm] => do
          let rd ← parseReg rd
          let rs1 ← parseReg rs1
          let imm8 ← parseSignedByteField imm
          .ok (.addi rd rs1 imm8)
      | _ => .error (.badOperandCount mnemonic)
  | "ADD" =>
      match operands with
      | [rd, rs1, rs2] => do
          let rd ← parseReg rd
          let rs1 ← parseReg rs1
          let rs2 ← parseReg rs2
          .ok (.add rd rs1 rs2)
      | _ => .error (.badOperandCount mnemonic)
  | "LB" =>
      match operands with
      | [rd, mem] => do
          let rd ← parseReg rd
          let (off8, rs1) ← parseMemOperand mem
          .ok (.lb rd rs1 off8)
      | _ => .error (.badOperandCount mnemonic)
  | "SB" =>
      match operands with
      | [rs2, mem] => do
          let rs2 ← parseReg rs2
          let (off8, rs1) ← parseMemOperand mem
          .ok (.sb rs2 rs1 off8)
      | _ => .error (.badOperandCount mnemonic)
  | "BEQ" =>
      match operands with
      | [rs1, rs2, target] => do
          let rs1 ← parseReg rs1
          let rs2 ← parseReg rs2
          let target ← parseBranchOperand target
          .ok (.beq rs1 rs2 target)
      | _ => .error (.badOperandCount mnemonic)
  | "GOTO" =>
      match operands with
      | [target] => do
          let target ← parseGotoOperand target
          .ok (.goto target)
      | _ => .error (.badOperandCount mnemonic)
  | "SLLI" =>
      match operands with
      | [rd, rs1, shamt] => do
          let rd ← parseReg rd
          let rs1 ← parseReg rs1
          let shamt8 ← parseRawByteField shamt
          .ok (.slli rd rs1 shamt8)
      | _ => .error (.badOperandCount mnemonic)
  | "SRLI" =>
      match operands with
      | [rd, rs1, shamt] => do
          let rd ← parseReg rd
          let rs1 ← parseReg rs1
          let shamt8 ← parseRawByteField shamt
          .ok (.srli rd rs1 shamt8)
      | _ => .error (.badOperandCount mnemonic)
  | "SRAI" =>
      match operands with
      | [rd, rs1, shamt] => do
          let rd ← parseReg rd
          let rs1 ← parseReg rs1
          let shamt8 ← parseRawByteField shamt
          .ok (.srai rd rs1 shamt8)
      | _ => .error (.badOperandCount mnemonic)
  | "MUL" =>
      match operands with
      | [rd, rs1, rs2] => do
          let rd ← parseReg rd
          let rs1 ← parseReg rs1
          let rs2 ← parseReg rs2
          .ok (.mul rd rs1 rs2)
      | _ => .error (.badOperandCount mnemonic)
  | "LI" =>
      match operands with
      | [rd, imm] => do
          let rd ← parseReg rd
          let imm8 ← parseSignedByteField imm
          .ok (.li rd imm8)
      | _ => .error (.badOperandCount mnemonic)
  | "MOV" =>
      match operands with
      | [rd, rs] => do
          let rd ← parseReg rd
          let rs ← parseReg rs
          .ok (.mov rd rs)
      | _ => .error (.badOperandCount mnemonic)
  | "BEQZ" =>
      match operands with
      | [rs, target] => do
          let rs ← parseReg rs
          let target ← parseBranchOperand target
          .ok (.beqz rs target)
      | _ => .error (.badOperandCount mnemonic)
  | "JMP" =>
      match operands with
      | [target] => do
          let target ← parseBranchOperand target
          .ok (.jmp target)
      | _ => .error (.badOperandCount mnemonic)
  | _ => .error (.unknownMnemonic mnemonic)

def parseLine (line : String) : Except AsmError ParsedLine :=
  let normalized := normalizeLine line
  if normalized.isEmpty then
    .ok { label? := none, instr? := none }
  else
    match splitOnChar normalized ':' with
    | [text] => do
        let instr ← parseInstructionText text
        .ok { label? := none, instr? := some instr }
    | [labelText, restText] =>
        let label := trimAsciiString labelText
        if validLabelName label then
          let rest := trimAsciiString restText
          if rest.isEmpty then
            .ok { label? := some label, instr? := none }
          else do
            let instr ← parseInstructionText rest
            .ok { label? := some label, instr? := some instr }
        else
          .error (.badLabel label)
    | _ => .error (.badOperandSyntax normalized)

end Asm
end Programmable
end TinyMemory
end Examples
end QfAbv
end LTS
end Ghot
