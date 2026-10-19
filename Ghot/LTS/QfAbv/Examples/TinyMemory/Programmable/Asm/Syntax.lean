import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Encoding

/-!
Syntax and error types for the programmable TinyMemory assembler.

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

/-- Parser/assembler errors for the primitive assembler slices. -/
inductive AsmError where
  | emptyInput
  | unknownMnemonic (s : String)
  | badLabel (label : String)
  | missingLabel (label : String)
  | duplicateLabel (label : String)
  | branchOffsetOutOfRange (label : String) (delta : Int)
  | gotoOffsetOutOfRange (label : String) (delta : Int)
  | misalignedBranchTarget (label : String) (target : Nat)
  | badRegister (s : String)
  | badInteger (s : String)
  | integerOutOfRange (s : String)
  | badOperandCount (mnemonic : String)
  | badOperandSyntax (s : String)
  deriving DecidableEq, Repr

/-- BEQ's third operand is either a raw byte field or a label awaiting lowering. -/
inductive BranchOperand where
  | raw (off8 : Byte)
  | label (name : String)
  deriving DecidableEq, Repr

/-- GOTO's operand is either a raw signed-24 payload or a label awaiting lowering. -/
inductive GotoOperand where
  | raw (off24 : BitVec 24)
  | label (name : String)
  deriving DecidableEq, Repr

/-- Parsed primitive instructions before label resolution. -/
inductive ParsedInstruction where
  | halt
  | addi (rd rs1 : RegIndex) (imm8 : Byte)
  | add (rd rs1 rs2 : RegIndex)
  | lb (rd rs1 : RegIndex) (off8 : Byte)
  | sb (rs2 rs1 : RegIndex) (off8 : Byte)
  | beq (rs1 rs2 : RegIndex) (target : BranchOperand)
  | goto (target : GotoOperand)
  | slli (rd rs1 : RegIndex) (shamt8 : Byte)
  | srli (rd rs1 : RegIndex) (shamt8 : Byte)
  | srai (rd rs1 : RegIndex) (shamt8 : Byte)
  | mul (rd rs1 rs2 : RegIndex)
  | li (rd : RegIndex) (imm8 : Byte)
  | mov (rd rs : RegIndex)
  | beqz (rs : RegIndex) (target : BranchOperand)
  | jmp (target : BranchOperand)
  deriving DecidableEq, Repr

/-- Instruction paired with its byte address and source line. -/
structure LocatedInstruction where
  pc : Addr
  sourceLine : Nat
  instr : ParsedInstruction
  deriving DecidableEq, Repr

structure ParsedLine where
  label? : Option String
  instr? : Option ParsedInstruction
  deriving DecidableEq, Repr


end Asm
end Programmable
end TinyMemory
end Examples
end QfAbv
end LTS
end Ghot
