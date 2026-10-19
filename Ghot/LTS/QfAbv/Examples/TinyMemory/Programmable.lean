import Std.Tactic.BVDecide
import Ghot.QfAbv.Eval
import Ghot.LTS.QfAbv.SymbolicTransitionSystem

/-!
Programmable TinyMemory implementation spine.

This module is built in small reviewed slices. It starts with the core
architectural substrate, then adds decode helpers and the programmable transition
system one instruction at a time. Assembler/loader/CLI, fixtures, and old fixed
TinyMemory migration are later commits.
-/

namespace Ghot
namespace LTS
namespace QfAbv

open _root_.Ghot.QfAbv

namespace Examples
namespace TinyMemory
namespace Programmable

/-- Explicit malformed/error terminal reasons for programmable TinyMemory. -/
inductive StuckReason where
  | invalidOpcode
  | invalidRegister
  | misalignedPc
  | misalignedTarget
  deriving DecidableEq, Repr

/-- Machine execution status/control for programmable TinyMemory. -/
inductive Status where
  | running
  | halted
  | stuck (reason : StuckReason)
  deriving DecidableEq, Repr

/-- 32-bit architectural words and data addresses. -/
abbrev wordWidth : Nat := 32

abbrev addrWidth : Nat := 32

abbrev byteWidth : Nat := 8

abbrev regIndexWidth : Nat := 3

abbrev numRegs : Nat := 8

abbrev instructionBytes : Nat := 4

abbrev Word := BitVec 32
abbrev Addr := BitVec 32
abbrev Byte := BitVec 8
abbrev RegIndex := BitVec 3
abbrev Regs := _root_.Ghot.QfAbv.Mem 3 32
abbrev Mem := _root_.Ghot.QfAbv.Mem 32 8

/-- Hardwired zero register index. -/
def x0 : RegIndex := 0#3

/-- Program counter declaration. -/
def pcDecl : Decl := { name := "pc", sort := .bv addrWidth }

/-- QF_ABV register array declaration. -/
def regsDecl : Decl := { name := "regs", sort := .array regIndexWidth wordWidth }

/-- Byte-addressed memory declaration. -/
def memDecl : Decl := { name := "mem", sort := .array addrWidth byteWidth }

/-- Programmable TinyMemory QF_ABV context. Order is part of the boundary. -/
def Γ : Ctx := [pcDecl, regsDecl, memDecl]

example : Γ.map Decl.name = ["pc", "regs", "mem"] := rfl

/-- `pc` is the first declaration in `Γ`. -/
def pcVar : Var Γ (.bv addrWidth) := Var.here

/-- `regs` is the second declaration in `Γ`. -/
def regsVar : Var Γ (.array regIndexWidth wordWidth) := Var.there Var.here

/-- `mem` is the third declaration in `Γ`. -/
def memVar : Var Γ (.array addrWidth byteWidth) := Var.there (Var.there Var.here)

def pcExpr : Expr Γ (.bv addrWidth) := Expr.var pcVar

def regsExpr : Expr Γ (.array regIndexWidth wordWidth) := Expr.var regsVar

def memExpr : Expr Γ (.array addrWidth byteWidth) := Expr.var memVar

/-- Primitive opcode byte for `HALT`. -/
def haltOpcode : Byte := 0x00#8

/-- Primitive opcode byte for `ADDI`. -/
def addiOpcode : Byte := 0x01#8

/-- Primitive opcode byte for `ADD`. -/
def addOpcode : Byte := 0x02#8

/-- Primitive opcode byte for `LB`. -/
def lbOpcode : Byte := 0x03#8

/-- Primitive opcode byte for `SB`. -/
def sbOpcode : Byte := 0x04#8

/-- Primitive opcode byte for `BEQ`. -/
def beqOpcode : Byte := 0x05#8

/-- Primitive opcode byte for `GOTO`. -/
def gotoOpcode : Byte := 0x06#8

/-- Primitive opcode byte for `SLLI`. -/
def slliOpcode : Byte := 0x07#8

/-- Primitive opcode byte for `SRLI`. -/
def srliOpcode : Byte := 0x08#8

/-- Primitive opcode byte for `SRAI`. -/
def sraiOpcode : Byte := 0x09#8

/-- Primitive opcode byte for `MUL`. -/
def mulOpcode : Byte := 0x0a#8

/-- Concrete zeroed register file. -/
def zeroRegs : Regs := fun _ => 0#32

/-- Concrete default-zero byte memory. -/
def zeroMem : Mem := fun _ => 0#8


/-- Architectural register read with x0 hardwired to zero. -/
def readReg (regs : Regs) (idx : RegIndex) : Word :=
  if idx = x0 then 0#32 else regs idx

/-- Architectural register write with x0 writes ignored. -/
def writeReg (regs : Regs) (idx : RegIndex) (value : Word) : Regs :=
  if idx = x0 then regs else Eval.memStore regs idx value

/-- Raw instruction register fields are valid only for byte values 0 through 7. -/
def validRegisterByte (b : Byte) : Bool :=
  b.ult (BitVec.ofNat byteWidth numRegs)

/-- Checked narrowing from raw byte field to the 3-bit register-array key. -/
def byteToRegIndex? (b : Byte) : Option RegIndex :=
  if validRegisterByte b then some (BitVec.ofNat regIndexWidth b.toNat) else none

/-- Narrow a known-valid raw register byte to the 3-bit register-array key. -/
def regIndexFromByte (b : Byte) : RegIndex :=
  BitVec.extractLsb 2 0 b

/-- Number of currently valid primitive opcode bytes.

TinyMemory opcode allocation is intentionally contiguous for now: `HALT` is
`0x00`, ordinary opcodes occupy `0x01` through `opcodeLimit - 1`, and the first
byte at `opcodeLimit` is invalid. If opcode allocation becomes sparse, concrete
and symbolic opcode validity MUST be redesigned together rather than letting the
ordinary-handler table diverge from the range check. -/
def opcodeLimit : Nat := 11

/-- Primitive opcode byte validity. -/
def validOpcodeByte (b : Byte) : Bool :=
  decide (b.toNat < opcodeLimit)

/-- Fallthrough program counter helper: `pc + 4`, not a general successor. -/
def fallthroughPc (pc : Addr) : Addr :=
  pc + 4#32

/-- Low-bit mask for four-byte instruction alignment. -/
def alignmentMask : Addr := 3#32

/-- Instruction fetch alignment predicate. Four-byte alignment is a low-bit mask check. -/
def pcAligned (pc : Addr) : Bool :=
  decide ((pc &&& alignmentMask) = 0#32)

/-- Sign-extend an instruction byte to an architectural word. -/
def sext8to32 (b : Byte) : Word :=
  BitVec.signExtend wordWidth b

/-- Pack three instruction bytes into a 24-bit little-endian displacement payload. -/
def pack24 (lo mid hi : Byte) : BitVec 24 :=
  hi ++ (mid ++ lo)

/-- Sign-extend a 24-bit displacement payload to an architectural word. -/
def sext24to32 (payload : BitVec 24) : Word :=
  BitVec.signExtend wordWidth payload

/-- Zero-extend an instruction/data byte to an architectural word. -/
def zeroExtend8to32 (b : Byte) : Word :=
  BitVec.zeroExtend wordWidth b

/-- Extract the low byte of an architectural word. -/
def low8 (w : Word) : Byte :=
  BitVec.extractLsb 7 0 w

/-- Address of an instruction byte field relative to `pc`. -/
def pcFieldAddr (pc : Addr) (offset : Nat) : Addr :=
  pc + BitVec.ofNat addrWidth offset

/-- Opcode byte at `pc + 0`. -/
def opByte (mem : Mem) (pc : Addr) : Byte :=
  mem (pcFieldAddr pc 0)

/-- Instruction byte field `a` at `pc + 1`. -/
def fieldA (mem : Mem) (pc : Addr) : Byte :=
  mem (pcFieldAddr pc 1)

/-- Instruction byte field `b` at `pc + 2`. -/
def fieldB (mem : Mem) (pc : Addr) : Byte :=
  mem (pcFieldAddr pc 2)

/-- Instruction byte field `c` at `pc + 3`. -/
def fieldC (mem : Mem) (pc : Addr) : Byte :=
  mem (pcFieldAddr pc 3)

def addiRd (mem : Mem) (pc : Addr) : RegIndex :=
  regIndexFromByte (fieldA mem pc)

def addiRs1 (mem : Mem) (pc : Addr) : RegIndex :=
  regIndexFromByte (fieldB mem pc)

def addiValue (regs : Regs) (mem : Mem) (pc : Addr) : Word :=
  readReg regs (addiRs1 mem pc) + sext8to32 (fieldC mem pc)

def addiRegs (regs : Regs) (mem : Mem) (pc : Addr) : Regs :=
  writeReg regs (addiRd mem pc) (addiValue regs mem pc)

def addRd (mem : Mem) (pc : Addr) : RegIndex :=
  regIndexFromByte (fieldA mem pc)

def addRs1 (mem : Mem) (pc : Addr) : RegIndex :=
  regIndexFromByte (fieldB mem pc)

def addRs2 (mem : Mem) (pc : Addr) : RegIndex :=
  regIndexFromByte (fieldC mem pc)

def addValue (regs : Regs) (mem : Mem) (pc : Addr) : Word :=
  readReg regs (addRs1 mem pc) + readReg regs (addRs2 mem pc)

def addRegs (regs : Regs) (mem : Mem) (pc : Addr) : Regs :=
  writeReg regs (addRd mem pc) (addValue regs mem pc)

def mulRd (mem : Mem) (pc : Addr) : RegIndex :=
  regIndexFromByte (fieldA mem pc)

def mulRs1 (mem : Mem) (pc : Addr) : RegIndex :=
  regIndexFromByte (fieldB mem pc)

def mulRs2 (mem : Mem) (pc : Addr) : RegIndex :=
  regIndexFromByte (fieldC mem pc)

def mulValue (regs : Regs) (mem : Mem) (pc : Addr) : Word :=
  readReg regs (mulRs1 mem pc) * readReg regs (mulRs2 mem pc)

def mulRegs (regs : Regs) (mem : Mem) (pc : Addr) : Regs :=
  writeReg regs (mulRd mem pc) (mulValue regs mem pc)

def lbRd (mem : Mem) (pc : Addr) : RegIndex :=
  regIndexFromByte (fieldA mem pc)

def lbRs1 (mem : Mem) (pc : Addr) : RegIndex :=
  regIndexFromByte (fieldB mem pc)

def lbAddr (regs : Regs) (mem : Mem) (pc : Addr) : Addr :=
  readReg regs (lbRs1 mem pc) + sext8to32 (fieldC mem pc)

def lbValue (regs : Regs) (mem : Mem) (pc : Addr) : Word :=
  zeroExtend8to32 (mem (lbAddr regs mem pc))

def lbRegs (regs : Regs) (mem : Mem) (pc : Addr) : Regs :=
  writeReg regs (lbRd mem pc) (lbValue regs mem pc)

def sbRs2 (mem : Mem) (pc : Addr) : RegIndex :=
  regIndexFromByte (fieldA mem pc)

def sbRs1 (mem : Mem) (pc : Addr) : RegIndex :=
  regIndexFromByte (fieldB mem pc)

def sbAddr (regs : Regs) (mem : Mem) (pc : Addr) : Addr :=
  readReg regs (sbRs1 mem pc) + sext8to32 (fieldC mem pc)

def sbByte (regs : Regs) (mem : Mem) (pc : Addr) : Byte :=
  low8 (readReg regs (sbRs2 mem pc))

def sbMem (regs : Regs) (mem : Mem) (pc : Addr) : Mem :=
  Eval.memStore mem (sbAddr regs mem pc) (sbByte regs mem pc)

def beqRs1 (mem : Mem) (pc : Addr) : RegIndex :=
  regIndexFromByte (fieldA mem pc)

def beqRs2 (mem : Mem) (pc : Addr) : RegIndex :=
  regIndexFromByte (fieldB mem pc)

def beqTarget (mem : Mem) (pc : Addr) : Addr :=
  pc + sext8to32 (fieldC mem pc)

def beqTaken (regs : Regs) (mem : Mem) (pc : Addr) : Bool :=
  decide (readReg regs (beqRs1 mem pc) = readReg regs (beqRs2 mem pc))

def gotoPayload (mem : Mem) (pc : Addr) : BitVec 24 :=
  pack24 (fieldA mem pc) (fieldB mem pc) (fieldC mem pc)

def gotoTarget (mem : Mem) (pc : Addr) : Addr :=
  pc + sext24to32 (gotoPayload mem pc)

/-- Architectural low-5 shift amount for 32-bit shift-immediate instructions. -/
def shamt5 (b : Byte) : BitVec 5 :=
  BitVec.extractLsb 4 0 b

/-- Same-width 32-bit shift amount used by Lean/QF_ABV bit-vector shifts. -/
def shamt32 (b : Byte) : Word :=
  BitVec.zeroExtend wordWidth (shamt5 b)

def slliRd (mem : Mem) (pc : Addr) : RegIndex :=
  regIndexFromByte (fieldA mem pc)

def slliRs1 (mem : Mem) (pc : Addr) : RegIndex :=
  regIndexFromByte (fieldB mem pc)

def slliShamt5 (mem : Mem) (pc : Addr) : BitVec 5 :=
  shamt5 (fieldC mem pc)

def slliShamt32 (mem : Mem) (pc : Addr) : Word :=
  shamt32 (fieldC mem pc)

def slliValue (regs : Regs) (mem : Mem) (pc : Addr) : Word :=
  readReg regs (slliRs1 mem pc) <<< slliShamt32 mem pc

def slliRegs (regs : Regs) (mem : Mem) (pc : Addr) : Regs :=
  writeReg regs (slliRd mem pc) (slliValue regs mem pc)

def srliRd (mem : Mem) (pc : Addr) : RegIndex :=
  regIndexFromByte (fieldA mem pc)

def srliRs1 (mem : Mem) (pc : Addr) : RegIndex :=
  regIndexFromByte (fieldB mem pc)

def srliShamt5 (mem : Mem) (pc : Addr) : BitVec 5 :=
  shamt5 (fieldC mem pc)

def srliShamt32 (mem : Mem) (pc : Addr) : Word :=
  shamt32 (fieldC mem pc)

def srliValue (regs : Regs) (mem : Mem) (pc : Addr) : Word :=
  readReg regs (srliRs1 mem pc) >>> srliShamt32 mem pc

def srliRegs (regs : Regs) (mem : Mem) (pc : Addr) : Regs :=
  writeReg regs (srliRd mem pc) (srliValue regs mem pc)

def sraiRd (mem : Mem) (pc : Addr) : RegIndex :=
  regIndexFromByte (fieldA mem pc)

def sraiRs1 (mem : Mem) (pc : Addr) : RegIndex :=
  regIndexFromByte (fieldB mem pc)

def sraiShamt5 (mem : Mem) (pc : Addr) : BitVec 5 :=
  shamt5 (fieldC mem pc)

def sraiShamt32 (mem : Mem) (pc : Addr) : Word :=
  shamt32 (fieldC mem pc)

def sraiValue (regs : Regs) (mem : Mem) (pc : Addr) : Word :=
  BitVec.sshiftRight' (readReg regs (sraiRs1 mem pc)) (sraiShamt32 mem pc)

def sraiRegs (regs : Regs) (mem : Mem) (pc : Addr) : Regs :=
  writeReg regs (sraiRd mem pc) (sraiValue regs mem pc)

/-- Concrete environment constructor for the programmable context. -/
def env (pc : Addr) (regs : Regs) (mem : Mem) : Env Γ :=
  Env.cons pc <| Env.cons regs <| Env.cons mem Env.nil

/-- Concrete configuration constructor for the programmable substrate. -/
def configAt (status : Status) (pc : Addr) (regs : Regs) (mem : Mem) : Config Status Γ :=
  { control := status, env := env pc regs mem }

/-- Expression-level instruction byte address helper. -/
def pcFieldAddrExpr (offset : Nat) : Expr Γ (.bv addrWidth) :=
  Expr.bvBin .add addrWidth pcExpr (Expr.bvLit addrWidth offset)

/-- Expression-level instruction byte load helper. -/
def byteAtPcExpr (offset : Nat) : Expr Γ (.bv byteWidth) :=
  Expr.select addrWidth byteWidth memExpr (pcFieldAddrExpr offset)

def opByteExpr : Expr Γ (.bv byteWidth) := byteAtPcExpr 0

def fieldAExpr : Expr Γ (.bv byteWidth) := byteAtPcExpr 1

def fieldBExpr : Expr Γ (.bv byteWidth) := byteAtPcExpr 2

def fieldCExpr : Expr Γ (.bv byteWidth) := byteAtPcExpr 3

def sext8to32Expr (b : Expr Γ (.bv byteWidth)) : Expr Γ (.bv wordWidth) :=
  Expr.signExt byteWidth (wordWidth - byteWidth) b

def pack24Expr (lo mid hi : Expr Γ (.bv byteWidth)) : Expr Γ (.bv 24) :=
  Expr.concat byteWidth 16 hi (Expr.concat byteWidth byteWidth mid lo)

def sext24to32Expr (payload : Expr Γ (.bv 24)) : Expr Γ (.bv wordWidth) :=
  Expr.signExt 24 (wordWidth - 24) payload

def zeroExtend8to32Expr (b : Expr Γ (.bv byteWidth)) : Expr Γ (.bv wordWidth) :=
  Expr.zeroExt byteWidth (wordWidth - byteWidth) b

def low8Expr (w : Expr Γ (.bv wordWidth)) : Expr Γ (.bv byteWidth) :=
  Expr.extract { hi := 7, lo := 0, hi_lt_width := by decide, lo_le_hi := by decide } w

/-- Expression-level low-5 shift amount for shift-immediate instructions. -/
def shamt5Expr (b : Expr Γ (.bv byteWidth)) : Expr Γ (.bv 5) :=
  Expr.extract { hi := 4, lo := 0, hi_lt_width := by decide, lo_le_hi := by decide } b

/-- Expression-level 32-bit shift amount required by same-width `Expr.bvBin`. -/
def shamt32Expr (b : Expr Γ (.bv byteWidth)) : Expr Γ (.bv wordWidth) :=
  Expr.zeroExt 5 (wordWidth - 5) (shamt5Expr b)


/-- Expression-level four-byte alignment predicate for the current `pc`. -/
def pcAlignedExpr : Expr Γ .bool :=
  Expr.eqBv addrWidth
    (Expr.bvBin .and addrWidth pcExpr (Expr.bvLit addrWidth alignmentMask.toNat))
    (Expr.bvLit addrWidth 0)

/-- Expression-level primitive opcode validity. -/
def validOpcodeExpr (op : Expr Γ (.bv byteWidth)) : Expr Γ .bool :=
  Expr.bvUlt byteWidth op (Expr.bvLit byteWidth opcodeLimit)

/-- Expression-level raw register-byte validity. -/
def validRegisterExpr (b : Expr Γ (.bv byteWidth)) : Expr Γ .bool :=
  Expr.bvUlt byteWidth b (Expr.bvLit byteWidth numRegs)

/-- Expression-level checked-byte narrowing target. Guard validity separately. -/
def regIndexFromByteExpr (b : Expr Γ (.bv byteWidth)) : Expr Γ (.bv regIndexWidth) :=
  Expr.extract { hi := 2, lo := 0, hi_lt_width := by decide, lo_le_hi := by decide } b

/-- Expression-level equality with a concrete opcode byte. -/
def opcodeEqExpr (opcode : Byte) : Expr Γ .bool :=
  Expr.eqBv byteWidth opByteExpr (Expr.bvLit byteWidth opcode.toNat)

/-- Guard for malformed instruction fetch address. -/
def misalignedPcGuard : Expr Γ .bool :=
  Expr.boolNot pcAlignedExpr

/-- Guard for aligned fetch with opcode byte outside the primitive table. -/
def invalidOpcodeGuard : Expr Γ .bool :=
  Expr.boolAnd pcAlignedExpr (Expr.boolNot (validOpcodeExpr opByteExpr))

/-- Guard for runtime HALT. HALT ignores trailing bytes. -/
def haltGuard : Expr Γ .bool :=
  Expr.boolAnd pcAlignedExpr (opcodeEqExpr haltOpcode)

def addiRdExpr : Expr Γ (.bv regIndexWidth) := regIndexFromByteExpr fieldAExpr

def addiRs1Expr : Expr Γ (.bv regIndexWidth) := regIndexFromByteExpr fieldBExpr

/-- ADDI register-field error guard. -/
def addiInvalidRegisterGuard : Expr Γ .bool :=
  Expr.boolAnd pcAlignedExpr <|
    Expr.boolAnd (opcodeEqExpr addiOpcode) <|
      Expr.boolOr
        (Expr.boolNot (validRegisterExpr fieldAExpr))
        (Expr.boolNot (validRegisterExpr fieldBExpr))

/-- ADDI well-formed instruction guard. -/
def addiGuard : Expr Γ .bool :=
  Expr.boolAnd pcAlignedExpr <|
    Expr.boolAnd (opcodeEqExpr addiOpcode) <|
      Expr.boolAnd (validRegisterExpr fieldAExpr) (validRegisterExpr fieldBExpr)

def fallthroughPcExpr : Expr Γ (.bv addrWidth) :=
  Expr.bvBin .add addrWidth pcExpr (Expr.bvLit addrWidth instructionBytes)

/-- Expression-level read helper for symbolic register indices. -/
def readRegExpr (idx : Expr Γ (.bv regIndexWidth)) : Expr Γ (.bv wordWidth) :=
  Expr.ite (Expr.eqBv regIndexWidth idx (Expr.bvLit regIndexWidth 0))
    (Expr.bvLit wordWidth 0)
    (Expr.select regIndexWidth wordWidth regsExpr idx)

/-- Expression-level write helper for symbolic register indices. -/
def writeRegExpr (idx : Expr Γ (.bv regIndexWidth))
    (value : Expr Γ (.bv wordWidth)) : Expr Γ (.array regIndexWidth wordWidth) :=
  Expr.ite (Expr.eqBv regIndexWidth idx (Expr.bvLit regIndexWidth 0))
    regsExpr
    (Expr.store regIndexWidth wordWidth regsExpr idx value)

def addiValueExpr : Expr Γ (.bv wordWidth) :=
  Expr.bvBin .add wordWidth (readRegExpr addiRs1Expr) (sext8to32Expr fieldCExpr)

def addiRegsExpr : Expr Γ (.array regIndexWidth wordWidth) :=
  writeRegExpr addiRdExpr addiValueExpr

def addRdExpr : Expr Γ (.bv regIndexWidth) := regIndexFromByteExpr fieldAExpr

def addRs1Expr : Expr Γ (.bv regIndexWidth) := regIndexFromByteExpr fieldBExpr

def addRs2Expr : Expr Γ (.bv regIndexWidth) := regIndexFromByteExpr fieldCExpr

/-- ADD register-field error guard. -/
def addInvalidRegisterGuard : Expr Γ .bool :=
  Expr.boolAnd pcAlignedExpr <|
    Expr.boolAnd (opcodeEqExpr addOpcode) <|
      Expr.boolOr
        (Expr.boolOr
          (Expr.boolNot (validRegisterExpr fieldAExpr))
          (Expr.boolNot (validRegisterExpr fieldBExpr)))
        (Expr.boolNot (validRegisterExpr fieldCExpr))

/-- ADD well-formed instruction guard. -/
def addGuard : Expr Γ .bool :=
  Expr.boolAnd pcAlignedExpr <|
    Expr.boolAnd (opcodeEqExpr addOpcode) <|
      Expr.boolAnd (validRegisterExpr fieldAExpr) <|
        Expr.boolAnd (validRegisterExpr fieldBExpr) (validRegisterExpr fieldCExpr)

def addValueExpr : Expr Γ (.bv wordWidth) :=
  Expr.bvBin .add wordWidth (readRegExpr addRs1Expr) (readRegExpr addRs2Expr)

def addRegsExpr : Expr Γ (.array regIndexWidth wordWidth) :=
  writeRegExpr addRdExpr addValueExpr

def mulRdExpr : Expr Γ (.bv regIndexWidth) := regIndexFromByteExpr fieldAExpr

def mulRs1Expr : Expr Γ (.bv regIndexWidth) := regIndexFromByteExpr fieldBExpr

def mulRs2Expr : Expr Γ (.bv regIndexWidth) := regIndexFromByteExpr fieldCExpr

/-- MUL register-field error guard. -/
def mulInvalidRegisterGuard : Expr Γ .bool :=
  Expr.boolAnd pcAlignedExpr <|
    Expr.boolAnd (opcodeEqExpr mulOpcode) <|
      Expr.boolOr
        (Expr.boolOr
          (Expr.boolNot (validRegisterExpr fieldAExpr))
          (Expr.boolNot (validRegisterExpr fieldBExpr)))
        (Expr.boolNot (validRegisterExpr fieldCExpr))

/-- MUL well-formed instruction guard. -/
def mulGuard : Expr Γ .bool :=
  Expr.boolAnd pcAlignedExpr <|
    Expr.boolAnd (opcodeEqExpr mulOpcode) <|
      Expr.boolAnd (validRegisterExpr fieldAExpr) <|
        Expr.boolAnd (validRegisterExpr fieldBExpr) (validRegisterExpr fieldCExpr)

def mulValueExpr : Expr Γ (.bv wordWidth) :=
  Expr.bvBin .mul wordWidth (readRegExpr mulRs1Expr) (readRegExpr mulRs2Expr)

def mulRegsExpr : Expr Γ (.array regIndexWidth wordWidth) :=
  writeRegExpr mulRdExpr mulValueExpr

def slliRdExpr : Expr Γ (.bv regIndexWidth) := regIndexFromByteExpr fieldAExpr

def slliRs1Expr : Expr Γ (.bv regIndexWidth) := regIndexFromByteExpr fieldBExpr

def slliShamt32Expr : Expr Γ (.bv wordWidth) := shamt32Expr fieldCExpr

/-- SLLI register-field error guard. -/
def slliInvalidRegisterGuard : Expr Γ .bool :=
  Expr.boolAnd pcAlignedExpr <|
    Expr.boolAnd (opcodeEqExpr slliOpcode) <|
      Expr.boolOr
        (Expr.boolNot (validRegisterExpr fieldAExpr))
        (Expr.boolNot (validRegisterExpr fieldBExpr))

/-- SLLI well-formed instruction guard. -/
def slliGuard : Expr Γ .bool :=
  Expr.boolAnd pcAlignedExpr <|
    Expr.boolAnd (opcodeEqExpr slliOpcode) <|
      Expr.boolAnd (validRegisterExpr fieldAExpr) (validRegisterExpr fieldBExpr)

def slliValueExpr : Expr Γ (.bv wordWidth) :=
  Expr.bvBin .shl wordWidth (readRegExpr slliRs1Expr) slliShamt32Expr

def slliRegsExpr : Expr Γ (.array regIndexWidth wordWidth) :=
  writeRegExpr slliRdExpr slliValueExpr

def srliRdExpr : Expr Γ (.bv regIndexWidth) := regIndexFromByteExpr fieldAExpr

def srliRs1Expr : Expr Γ (.bv regIndexWidth) := regIndexFromByteExpr fieldBExpr

def srliShamt32Expr : Expr Γ (.bv wordWidth) := shamt32Expr fieldCExpr

/-- SRLI register-field error guard. -/
def srliInvalidRegisterGuard : Expr Γ .bool :=
  Expr.boolAnd pcAlignedExpr <|
    Expr.boolAnd (opcodeEqExpr srliOpcode) <|
      Expr.boolOr
        (Expr.boolNot (validRegisterExpr fieldAExpr))
        (Expr.boolNot (validRegisterExpr fieldBExpr))

/-- SRLI well-formed instruction guard. -/
def srliGuard : Expr Γ .bool :=
  Expr.boolAnd pcAlignedExpr <|
    Expr.boolAnd (opcodeEqExpr srliOpcode) <|
      Expr.boolAnd (validRegisterExpr fieldAExpr) (validRegisterExpr fieldBExpr)

def srliValueExpr : Expr Γ (.bv wordWidth) :=
  Expr.bvBin .lshr wordWidth (readRegExpr srliRs1Expr) srliShamt32Expr

def srliRegsExpr : Expr Γ (.array regIndexWidth wordWidth) :=
  writeRegExpr srliRdExpr srliValueExpr

def sraiRdExpr : Expr Γ (.bv regIndexWidth) := regIndexFromByteExpr fieldAExpr

def sraiRs1Expr : Expr Γ (.bv regIndexWidth) := regIndexFromByteExpr fieldBExpr

def sraiShamt32Expr : Expr Γ (.bv wordWidth) := shamt32Expr fieldCExpr

/-- SRAI register-field error guard. -/
def sraiInvalidRegisterGuard : Expr Γ .bool :=
  Expr.boolAnd pcAlignedExpr <|
    Expr.boolAnd (opcodeEqExpr sraiOpcode) <|
      Expr.boolOr
        (Expr.boolNot (validRegisterExpr fieldAExpr))
        (Expr.boolNot (validRegisterExpr fieldBExpr))

/-- SRAI well-formed instruction guard. -/
def sraiGuard : Expr Γ .bool :=
  Expr.boolAnd pcAlignedExpr <|
    Expr.boolAnd (opcodeEqExpr sraiOpcode) <|
      Expr.boolAnd (validRegisterExpr fieldAExpr) (validRegisterExpr fieldBExpr)

def sraiValueExpr : Expr Γ (.bv wordWidth) :=
  Expr.bvBin .ashr wordWidth (readRegExpr sraiRs1Expr) sraiShamt32Expr

def sraiRegsExpr : Expr Γ (.array regIndexWidth wordWidth) :=
  writeRegExpr sraiRdExpr sraiValueExpr

def lbRdExpr : Expr Γ (.bv regIndexWidth) := regIndexFromByteExpr fieldAExpr

def lbRs1Expr : Expr Γ (.bv regIndexWidth) := regIndexFromByteExpr fieldBExpr

/-- LB register-field error guard. -/
def lbInvalidRegisterGuard : Expr Γ .bool :=
  Expr.boolAnd pcAlignedExpr <|
    Expr.boolAnd (opcodeEqExpr lbOpcode) <|
      Expr.boolOr
        (Expr.boolNot (validRegisterExpr fieldAExpr))
        (Expr.boolNot (validRegisterExpr fieldBExpr))

/-- LB well-formed instruction guard. -/
def lbGuard : Expr Γ .bool :=
  Expr.boolAnd pcAlignedExpr <|
    Expr.boolAnd (opcodeEqExpr lbOpcode) <|
      Expr.boolAnd (validRegisterExpr fieldAExpr) (validRegisterExpr fieldBExpr)

def lbAddrExpr : Expr Γ (.bv addrWidth) :=
  Expr.bvBin .add addrWidth (readRegExpr lbRs1Expr) (sext8to32Expr fieldCExpr)

def lbValueExpr : Expr Γ (.bv wordWidth) :=
  zeroExtend8to32Expr (Expr.select addrWidth byteWidth memExpr lbAddrExpr)

def lbRegsExpr : Expr Γ (.array regIndexWidth wordWidth) :=
  writeRegExpr lbRdExpr lbValueExpr

def sbRs2Expr : Expr Γ (.bv regIndexWidth) := regIndexFromByteExpr fieldAExpr

def sbRs1Expr : Expr Γ (.bv regIndexWidth) := regIndexFromByteExpr fieldBExpr

/-- SB register-field error guard. Field A is `rs2`; field B is `rs1`. -/
def sbInvalidRegisterGuard : Expr Γ .bool :=
  Expr.boolAnd pcAlignedExpr <|
    Expr.boolAnd (opcodeEqExpr sbOpcode) <|
      Expr.boolOr
        (Expr.boolNot (validRegisterExpr fieldAExpr))
        (Expr.boolNot (validRegisterExpr fieldBExpr))

/-- SB well-formed instruction guard. Field A is `rs2`; field B is `rs1`. -/
def sbGuard : Expr Γ .bool :=
  Expr.boolAnd pcAlignedExpr <|
    Expr.boolAnd (opcodeEqExpr sbOpcode) <|
      Expr.boolAnd (validRegisterExpr fieldAExpr) (validRegisterExpr fieldBExpr)

def sbAddrExpr : Expr Γ (.bv addrWidth) :=
  Expr.bvBin .add addrWidth (readRegExpr sbRs1Expr) (sext8to32Expr fieldCExpr)

def sbByteExpr : Expr Γ (.bv byteWidth) :=
  low8Expr (readRegExpr sbRs2Expr)

def sbMemExpr : Expr Γ (.array addrWidth byteWidth) :=
  Expr.store addrWidth byteWidth memExpr sbAddrExpr sbByteExpr

def beqRs1Expr : Expr Γ (.bv regIndexWidth) := regIndexFromByteExpr fieldAExpr

def beqRs2Expr : Expr Γ (.bv regIndexWidth) := regIndexFromByteExpr fieldBExpr

def beqTargetExpr : Expr Γ (.bv addrWidth) :=
  Expr.bvBin .add addrWidth pcExpr (sext8to32Expr fieldCExpr)

def gotoPayloadExpr : Expr Γ (.bv 24) :=
  pack24Expr fieldAExpr fieldBExpr fieldCExpr

def gotoTargetExpr : Expr Γ (.bv addrWidth) :=
  Expr.bvBin .add addrWidth pcExpr (sext24to32Expr gotoPayloadExpr)

/-- BEQ register-field error guard. -/
def beqInvalidRegisterGuard : Expr Γ .bool :=
  Expr.boolAnd pcAlignedExpr <|
    Expr.boolAnd (opcodeEqExpr beqOpcode) <|
      Expr.boolOr
        (Expr.boolNot (validRegisterExpr fieldAExpr))
        (Expr.boolNot (validRegisterExpr fieldBExpr))

/-- Common BEQ well-formed register guard prefix. -/
def beqValidRegisterGuard : Expr Γ .bool :=
  Expr.boolAnd pcAlignedExpr <|
    Expr.boolAnd (opcodeEqExpr beqOpcode) <|
      Expr.boolAnd (validRegisterExpr fieldAExpr) (validRegisterExpr fieldBExpr)

def beqEqExpr : Expr Γ .bool :=
  Expr.eqBv wordWidth (readRegExpr beqRs1Expr) (readRegExpr beqRs2Expr)

def beqTargetAlignedExpr : Expr Γ .bool :=
  Expr.eqBv addrWidth
    (Expr.bvBin .and addrWidth beqTargetExpr (Expr.bvLit addrWidth alignmentMask.toNat))
    (Expr.bvLit addrWidth 0)

/-- BEQ taken branch with aligned target. -/
def beqTakenGuard : Expr Γ .bool :=
  Expr.boolAnd beqValidRegisterGuard <| Expr.boolAnd beqEqExpr beqTargetAlignedExpr

/-- BEQ taken branch with misaligned target. -/
def beqMisalignedTargetGuard : Expr Γ .bool :=
  Expr.boolAnd beqValidRegisterGuard <|
    Expr.boolAnd beqEqExpr (Expr.boolNot beqTargetAlignedExpr)

/-- BEQ not-taken fallthrough branch. Target alignment is irrelevant when not taken. -/
def beqNotTakenGuard : Expr Γ .bool :=
  Expr.boolAnd beqValidRegisterGuard (Expr.boolNot beqEqExpr)

def gotoValidOpcodeGuard : Expr Γ .bool :=
  Expr.boolAnd pcAlignedExpr (opcodeEqExpr gotoOpcode)

def gotoTargetAlignedExpr : Expr Γ .bool :=
  Expr.eqBv addrWidth
    (Expr.bvBin .and addrWidth gotoTargetExpr (Expr.bvLit addrWidth alignmentMask.toNat))
    (Expr.bvLit addrWidth 0)

/-- GOTO with aligned target. -/
def gotoAlignedGuard : Expr Γ .bool :=
  Expr.boolAnd gotoValidOpcodeGuard gotoTargetAlignedExpr

/-- GOTO with misaligned target. -/
def gotoMisalignedTargetGuard : Expr Γ .bool :=
  Expr.boolAnd gotoValidOpcodeGuard (Expr.boolNot gotoTargetAlignedExpr)

/-! ## Initial programmable transition system: terminal/stuck skeleton + HALT -/

/-- Identity update over the architectural QF_ABV state. -/
def identityUpdate : StateUpdate Γ Γ :=
  StateUpdate.cons pcExpr <|
  StateUpdate.cons regsExpr <|
  StateUpdate.cons memExpr <|
  StateUpdate.nil

def labelWithGuard (guard : Expr Γ .bool) : SymbolicLabel Γ where
  guard := guard
  update := identityUpdate

def misalignedPcLabel : SymbolicLabel Γ := labelWithGuard misalignedPcGuard

def invalidOpcodeLabel : SymbolicLabel Γ := labelWithGuard invalidOpcodeGuard

def haltLabel : SymbolicLabel Γ := labelWithGuard haltGuard

def addiInvalidRegisterLabel : SymbolicLabel Γ := labelWithGuard addiInvalidRegisterGuard

def addInvalidRegisterLabel : SymbolicLabel Γ := labelWithGuard addInvalidRegisterGuard

def lbInvalidRegisterLabel : SymbolicLabel Γ := labelWithGuard lbInvalidRegisterGuard

def sbInvalidRegisterLabel : SymbolicLabel Γ := labelWithGuard sbInvalidRegisterGuard

def beqInvalidRegisterLabel : SymbolicLabel Γ := labelWithGuard beqInvalidRegisterGuard

def slliInvalidRegisterLabel : SymbolicLabel Γ := labelWithGuard slliInvalidRegisterGuard

def srliInvalidRegisterLabel : SymbolicLabel Γ := labelWithGuard srliInvalidRegisterGuard

def sraiInvalidRegisterLabel : SymbolicLabel Γ := labelWithGuard sraiInvalidRegisterGuard

def mulInvalidRegisterLabel : SymbolicLabel Γ := labelWithGuard mulInvalidRegisterGuard

def addiUpdate : StateUpdate Γ Γ :=
  StateUpdate.cons fallthroughPcExpr <|
  StateUpdate.cons addiRegsExpr <|
  StateUpdate.cons memExpr <|
  StateUpdate.nil

def addiLabel : SymbolicLabel Γ where
  guard := addiGuard
  update := addiUpdate

def addUpdate : StateUpdate Γ Γ :=
  StateUpdate.cons fallthroughPcExpr <|
  StateUpdate.cons addRegsExpr <|
  StateUpdate.cons memExpr <|
  StateUpdate.nil

def addLabel : SymbolicLabel Γ where
  guard := addGuard
  update := addUpdate

def mulUpdate : StateUpdate Γ Γ :=
  StateUpdate.cons fallthroughPcExpr <|
  StateUpdate.cons mulRegsExpr <|
  StateUpdate.cons memExpr <|
  StateUpdate.nil

def mulLabel : SymbolicLabel Γ where
  guard := mulGuard
  update := mulUpdate

def lbUpdate : StateUpdate Γ Γ :=
  StateUpdate.cons fallthroughPcExpr <|
  StateUpdate.cons lbRegsExpr <|
  StateUpdate.cons memExpr <|
  StateUpdate.nil

def lbLabel : SymbolicLabel Γ where
  guard := lbGuard
  update := lbUpdate

def sbUpdate : StateUpdate Γ Γ :=
  StateUpdate.cons fallthroughPcExpr <|
  StateUpdate.cons regsExpr <|
  StateUpdate.cons sbMemExpr <|
  StateUpdate.nil

def sbLabel : SymbolicLabel Γ where
  guard := sbGuard
  update := sbUpdate

def beqTakenUpdate : StateUpdate Γ Γ :=
  StateUpdate.cons beqTargetExpr <|
  StateUpdate.cons regsExpr <|
  StateUpdate.cons memExpr <|
  StateUpdate.nil

def beqFallthroughUpdate : StateUpdate Γ Γ :=
  StateUpdate.cons fallthroughPcExpr <|
  StateUpdate.cons regsExpr <|
  StateUpdate.cons memExpr <|
  StateUpdate.nil

def beqTakenLabel : SymbolicLabel Γ where
  guard := beqTakenGuard
  update := beqTakenUpdate

def beqMisalignedTargetLabel : SymbolicLabel Γ := labelWithGuard beqMisalignedTargetGuard

def beqNotTakenLabel : SymbolicLabel Γ where
  guard := beqNotTakenGuard
  update := beqFallthroughUpdate

def gotoUpdate : StateUpdate Γ Γ :=
  StateUpdate.cons gotoTargetExpr <|
  StateUpdate.cons regsExpr <|
  StateUpdate.cons memExpr <|
  StateUpdate.nil

def gotoAlignedLabel : SymbolicLabel Γ where
  guard := gotoAlignedGuard
  update := gotoUpdate

def gotoMisalignedTargetLabel : SymbolicLabel Γ := labelWithGuard gotoMisalignedTargetGuard

def slliUpdate : StateUpdate Γ Γ :=
  StateUpdate.cons fallthroughPcExpr <|
  StateUpdate.cons slliRegsExpr <|
  StateUpdate.cons memExpr <|
  StateUpdate.nil

def slliLabel : SymbolicLabel Γ where
  guard := slliGuard
  update := slliUpdate

def srliUpdate : StateUpdate Γ Γ :=
  StateUpdate.cons fallthroughPcExpr <|
  StateUpdate.cons srliRegsExpr <|
  StateUpdate.cons memExpr <|
  StateUpdate.nil

def srliLabel : SymbolicLabel Γ where
  guard := srliGuard
  update := srliUpdate

def sraiUpdate : StateUpdate Γ Γ :=
  StateUpdate.cons fallthroughPcExpr <|
  StateUpdate.cons sraiRegsExpr <|
  StateUpdate.cons memExpr <|
  StateUpdate.nil

def sraiLabel : SymbolicLabel Γ where
  guard := sraiGuard
  update := sraiUpdate

/-- Running from a misaligned pc gets stuck before fetching opcode fields. -/
def misalignedPcTransition : SymbolicTransition Status Γ where
  src := .running
  tgt := some (.stuck .misalignedPc)
  label := misalignedPcLabel

/-- Running from an aligned pc with an opcode outside `0x00..0x05` gets stuck. -/
def invalidOpcodeTransition : SymbolicTransition Status Γ where
  src := .running
  tgt := some (.stuck .invalidOpcode)
  label := invalidOpcodeLabel

/-- Runtime HALT succeeds and preserves pc/registers/memory. -/
def haltTransition : SymbolicTransition Status Γ where
  src := .running
  tgt := some .halted
  label := haltLabel

/-- ADDI with malformed register fields gets stuck before applying an update. -/
def addiInvalidRegisterTransition : SymbolicTransition Status Γ where
  src := .running
  tgt := some (.stuck .invalidRegister)
  label := addiInvalidRegisterLabel

/-- ADDI updates one register and advances to the fallthrough pc. -/
def addiTransition : SymbolicTransition Status Γ where
  src := .running
  tgt := some .running
  label := addiLabel

/-- ADD with malformed register fields gets stuck before applying an update. -/
def addInvalidRegisterTransition : SymbolicTransition Status Γ where
  src := .running
  tgt := some (.stuck .invalidRegister)
  label := addInvalidRegisterLabel

/-- ADD updates one register and advances to the fallthrough pc. -/
def addTransition : SymbolicTransition Status Γ where
  src := .running
  tgt := some .running
  label := addLabel

/-- MUL with malformed register fields gets stuck before applying an update. -/
def mulInvalidRegisterTransition : SymbolicTransition Status Γ where
  src := .running
  tgt := some (.stuck .invalidRegister)
  label := mulInvalidRegisterLabel

/-- MUL updates one register with the low 32 bits of the product and advances to the fallthrough pc. -/
def mulTransition : SymbolicTransition Status Γ where
  src := .running
  tgt := some .running
  label := mulLabel

/-- LB with malformed register fields gets stuck before applying an update. -/
def lbInvalidRegisterTransition : SymbolicTransition Status Γ where
  src := .running
  tgt := some (.stuck .invalidRegister)
  label := lbInvalidRegisterLabel

/-- LB zero-extends one byte from memory into a register and advances pc. -/
def lbTransition : SymbolicTransition Status Γ where
  src := .running
  tgt := some .running
  label := lbLabel

/-- SB with malformed register fields gets stuck before applying an update. -/
def sbInvalidRegisterTransition : SymbolicTransition Status Γ where
  src := .running
  tgt := some (.stuck .invalidRegister)
  label := sbInvalidRegisterLabel

/-- SB stores one low byte into memory and advances pc. -/
def sbTransition : SymbolicTransition Status Γ where
  src := .running
  tgt := some .running
  label := sbLabel

/-- BEQ with malformed register fields gets stuck before evaluating the branch. -/
def beqInvalidRegisterTransition : SymbolicTransition Status Γ where
  src := .running
  tgt := some (.stuck .invalidRegister)
  label := beqInvalidRegisterLabel

/-- Taken BEQ with misaligned target gets stuck. -/
def beqMisalignedTargetTransition : SymbolicTransition Status Γ where
  src := .running
  tgt := some (.stuck .misalignedTarget)
  label := beqMisalignedTargetLabel

/-- Taken BEQ with aligned target jumps to the pc-relative target. -/
def beqTakenTransition : SymbolicTransition Status Γ where
  src := .running
  tgt := some .running
  label := beqTakenLabel

/-- Not-taken BEQ falls through; target alignment is irrelevant. -/
def beqNotTakenTransition : SymbolicTransition Status Γ where
  src := .running
  tgt := some .running
  label := beqNotTakenLabel

/-- GOTO with aligned target jumps to the pc-relative 24-bit target. -/
def gotoAlignedTransition : SymbolicTransition Status Γ where
  src := .running
  tgt := some .running
  label := gotoAlignedLabel

/-- GOTO with misaligned target gets stuck. -/
def gotoMisalignedTargetTransition : SymbolicTransition Status Γ where
  src := .running
  tgt := some (.stuck .misalignedTarget)
  label := gotoMisalignedTargetLabel

/-- SLLI with malformed register fields gets stuck before applying an update. -/
def slliInvalidRegisterTransition : SymbolicTransition Status Γ where
  src := .running
  tgt := some (.stuck .invalidRegister)
  label := slliInvalidRegisterLabel

/-- SLLI shifts left by the low five bits of the immediate and advances pc. -/
def slliTransition : SymbolicTransition Status Γ where
  src := .running
  tgt := some .running
  label := slliLabel

/-- SRLI with malformed register fields gets stuck before applying an update. -/
def srliInvalidRegisterTransition : SymbolicTransition Status Γ where
  src := .running
  tgt := some (.stuck .invalidRegister)
  label := srliInvalidRegisterLabel

/-- SRLI shifts right logically by the low five bits of the immediate and advances pc. -/
def srliTransition : SymbolicTransition Status Γ where
  src := .running
  tgt := some .running
  label := srliLabel

/-- SRAI with malformed register fields gets stuck before applying an update. -/
def sraiInvalidRegisterTransition : SymbolicTransition Status Γ where
  src := .running
  tgt := some (.stuck .invalidRegister)
  label := sraiInvalidRegisterLabel

/-- SRAI shifts right arithmetically by the low five bits of the immediate and advances pc. -/
def sraiTransition : SymbolicTransition Status Γ where
  src := .running
  tgt := some .running
  label := sraiLabel

theorem misalignedPcTransition_label_guard :
    misalignedPcTransition.label.guard = misalignedPcGuard := rfl

theorem invalidOpcodeTransition_label_guard :
    invalidOpcodeTransition.label.guard = invalidOpcodeGuard := rfl

theorem haltTransition_label_guard :
    haltTransition.label.guard = haltGuard := rfl

theorem addiInvalidRegisterTransition_label_guard :
    addiInvalidRegisterTransition.label.guard = addiInvalidRegisterGuard := rfl

theorem addiTransition_label_guard :
    addiTransition.label.guard = addiGuard := rfl

theorem addInvalidRegisterTransition_label_guard :
    addInvalidRegisterTransition.label.guard = addInvalidRegisterGuard := rfl

theorem addTransition_label_guard :
    addTransition.label.guard = addGuard := rfl

theorem mulInvalidRegisterTransition_label_guard :
    mulInvalidRegisterTransition.label.guard = mulInvalidRegisterGuard := rfl

theorem mulTransition_label_guard :
    mulTransition.label.guard = mulGuard := rfl

theorem lbInvalidRegisterTransition_label_guard :
    lbInvalidRegisterTransition.label.guard = lbInvalidRegisterGuard := rfl

theorem lbTransition_label_guard :
    lbTransition.label.guard = lbGuard := rfl

theorem sbInvalidRegisterTransition_label_guard :
    sbInvalidRegisterTransition.label.guard = sbInvalidRegisterGuard := rfl

theorem sbTransition_label_guard :
    sbTransition.label.guard = sbGuard := rfl

theorem beqInvalidRegisterTransition_label_guard :
    beqInvalidRegisterTransition.label.guard = beqInvalidRegisterGuard := rfl

theorem beqMisalignedTargetTransition_label_guard :
    beqMisalignedTargetTransition.label.guard = beqMisalignedTargetGuard := rfl

theorem beqTakenTransition_label_guard :
    beqTakenTransition.label.guard = beqTakenGuard := rfl

theorem beqNotTakenTransition_label_guard :
    beqNotTakenTransition.label.guard = beqNotTakenGuard := rfl

theorem gotoMisalignedTargetTransition_label_guard :
    gotoMisalignedTargetTransition.label.guard = gotoMisalignedTargetGuard := rfl

theorem gotoAlignedTransition_label_guard :
    gotoAlignedTransition.label.guard = gotoAlignedGuard := rfl

theorem slliInvalidRegisterTransition_label_guard :
    slliInvalidRegisterTransition.label.guard = slliInvalidRegisterGuard := rfl

theorem slliTransition_label_guard :
    slliTransition.label.guard = slliGuard := rfl

theorem srliInvalidRegisterTransition_label_guard :
    srliInvalidRegisterTransition.label.guard = srliInvalidRegisterGuard := rfl

theorem srliTransition_label_guard :
    srliTransition.label.guard = srliGuard := rfl

theorem sraiInvalidRegisterTransition_label_guard :
    sraiInvalidRegisterTransition.label.guard = sraiInvalidRegisterGuard := rfl

theorem sraiTransition_label_guard :
    sraiTransition.label.guard = sraiGuard := rfl

/-- Running transition bucket before adding SRLI. Kept factored so later opcode
uniqueness proofs can reuse the already-checked prefix instead of redoing the
full pairwise proof after each opcode extension. -/
def runningTransitionsPreSrli : List (SymbolicTransition Status Γ) :=
  [ misalignedPcTransition
  , invalidOpcodeTransition
  , haltTransition
  , addiInvalidRegisterTransition
  , addiTransition
  , addInvalidRegisterTransition
  , addTransition
  , lbInvalidRegisterTransition
  , lbTransition
  , sbInvalidRegisterTransition
  , sbTransition
  , beqInvalidRegisterTransition
  , beqMisalignedTargetTransition
  , beqTakenTransition
  , beqNotTakenTransition
  , gotoMisalignedTargetTransition
  , gotoAlignedTransition
  , slliInvalidRegisterTransition
  , slliTransition
  ]

/-- Running transition bucket before adding SRAI. -/
def runningTransitionsPreSrai : List (SymbolicTransition Status Γ) :=
  runningTransitionsPreSrli ++ [srliInvalidRegisterTransition, srliTransition]

/-- Running transition bucket before adding MUL. -/
def runningTransitionsPreMul : List (SymbolicTransition Status Γ) :=
  runningTransitionsPreSrai ++ [sraiInvalidRegisterTransition, sraiTransition]

/-- Current running transition bucket after adding MUL. -/
def runningTransitions : List (SymbolicTransition Status Γ) :=
  runningTransitionsPreMul ++ [mulInvalidRegisterTransition, mulTransition]

/-- Current programmable transition system. All currently admitted primitive opcodes are implemented. -/
def C : SymbolicTransitionSystem Status Γ (SymbolicTransition Status Γ) where
  edgeSemantics := SymbolicTransition.edgeSemantics
  transAt
    | .running => runningTransitions
    | .halted => []
    | .stuck _ => []

@[simp] theorem C_edgeSemantics :
    C.edgeSemantics = SymbolicTransition.edgeSemantics := rfl

/-- The programmable transition system stores every edge in the bucket matching
its source control status. -/
theorem C_wellFormed : C.WellFormed := by
  intro c t hmem
  cases c with
  | running =>
      simp [C, runningTransitions, runningTransitionsPreMul, runningTransitionsPreSrai, runningTransitionsPreSrli] at hmem
      rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        subst t <;> rfl
  | halted => simp [C] at hmem
  | stuck reason => simp [C] at hmem

/-- Halted states are terminal in the source-keyed STS. -/
theorem halted_no_step : C.transAt .halted = [] := rfl

/-- Stuck states are terminal in the source-keyed STS. -/
theorem stuck_no_step (reason : StuckReason) : C.transAt (.stuck reason) = [] := rfl

/-- Executable view of the currently enabled outgoing edges from a configuration. -/
def enabledTransitions (cfg : Config Status Γ) : List (SymbolicTransition Status Γ) :=
  (C.transAt cfg.control).filter fun t => Eval.evalBool cfg.env t.label.guard

/-- Halted configurations have no enabled outgoing edge. -/
theorem halted_no_enabled (env : Env Γ) :
    enabledTransitions { control := .halted, env := env } = [] := rfl

/-- Stuck configurations have no enabled outgoing edge. -/
theorem stuck_no_enabled (reason : StuckReason) (env : Env Γ) :
    enabledTransitions { control := .stuck reason, env := env } = [] := rfl

set_option maxHeartbeats 800000 in
/-- The pre-SRLI running transition bucket has at most one enabled transition.

This is the SLLI-era pairwise proof over the stable prefix. Keeping it separate
prevents each later opcode from re-expanding the whole historical cross-product. -/
theorem running_enabled_unique_preSrli (env : Env Γ) {t₁ t₂ : SymbolicTransition Status Γ}
    (hmem₁ : t₁ ∈ runningTransitionsPreSrli) (hmem₂ : t₂ ∈ runningTransitionsPreSrli)
    (hen₁ : Eval.evalBool env t₁.label.guard = true)
    (hen₂ : Eval.evalBool env t₂.label.guard = true) :
    t₁ = t₂ := by
  simp [runningTransitionsPreSrli] at hmem₁ hmem₂
  rcases hmem₁ with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst t₁ <;>
    rcases hmem₂ with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst t₂ <;>
    first
    | rfl
    | exfalso
      simp [ misalignedPcTransition_label_guard, invalidOpcodeTransition_label_guard
           , haltTransition_label_guard
           , addiInvalidRegisterTransition_label_guard, addiTransition_label_guard
           , addInvalidRegisterTransition_label_guard, addTransition_label_guard
           , lbInvalidRegisterTransition_label_guard, lbTransition_label_guard
           , sbInvalidRegisterTransition_label_guard, sbTransition_label_guard
           , beqInvalidRegisterTransition_label_guard, beqMisalignedTargetTransition_label_guard
           , beqTakenTransition_label_guard, beqNotTakenTransition_label_guard
           , gotoMisalignedTargetTransition_label_guard, gotoAlignedTransition_label_guard
           , slliInvalidRegisterTransition_label_guard, slliTransition_label_guard
           , misalignedPcGuard, invalidOpcodeGuard, haltGuard
           , addiInvalidRegisterGuard, addiGuard
           , addInvalidRegisterGuard, addGuard
           , lbInvalidRegisterGuard, lbGuard
           , sbInvalidRegisterGuard, sbGuard
           , beqInvalidRegisterGuard, beqMisalignedTargetGuard, beqTakenGuard, beqNotTakenGuard
           , beqValidRegisterGuard, beqEqExpr, beqTargetAlignedExpr
           , gotoMisalignedTargetGuard, gotoAlignedGuard, gotoValidOpcodeGuard, gotoTargetAlignedExpr
           , slliInvalidRegisterGuard, slliGuard
           , validOpcodeExpr, validRegisterExpr, opcodeEqExpr, pcAlignedExpr
           , Eval.eval] at hen₁ hen₂
      simp_all [haltOpcode, addiOpcode, addOpcode, lbOpcode, sbOpcode, beqOpcode, gotoOpcode, slliOpcode,
        byteWidth, numRegs, opcodeLimit] <;>
      try bv_decide

/-- No pre-SRLI transition can be enabled together with SRLI's malformed-register edge. -/
theorem running_preSrli_enabled_not_srliInvalid (env : Env Γ) {t : SymbolicTransition Status Γ}
    (hmem : t ∈ runningTransitionsPreSrli)
    (hen : Eval.evalBool env t.label.guard = true)
    (hSrli : Eval.evalBool env srliInvalidRegisterTransition.label.guard = true) :
    False := by
  simp [runningTransitionsPreSrli] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst t <;>
    simp [ misalignedPcTransition_label_guard, invalidOpcodeTransition_label_guard
         , haltTransition_label_guard
         , addiInvalidRegisterTransition_label_guard, addiTransition_label_guard
         , addInvalidRegisterTransition_label_guard, addTransition_label_guard
         , lbInvalidRegisterTransition_label_guard, lbTransition_label_guard
         , sbInvalidRegisterTransition_label_guard, sbTransition_label_guard
         , beqInvalidRegisterTransition_label_guard, beqMisalignedTargetTransition_label_guard
         , beqTakenTransition_label_guard, beqNotTakenTransition_label_guard
         , gotoMisalignedTargetTransition_label_guard, gotoAlignedTransition_label_guard
         , slliInvalidRegisterTransition_label_guard, slliTransition_label_guard
         , srliInvalidRegisterTransition_label_guard
         , misalignedPcGuard, invalidOpcodeGuard, haltGuard
         , addiInvalidRegisterGuard, addiGuard
         , addInvalidRegisterGuard, addGuard
         , lbInvalidRegisterGuard, lbGuard
         , sbInvalidRegisterGuard, sbGuard
         , beqInvalidRegisterGuard, beqMisalignedTargetGuard, beqTakenGuard, beqNotTakenGuard
         , beqValidRegisterGuard, beqEqExpr, beqTargetAlignedExpr
         , gotoMisalignedTargetGuard, gotoAlignedGuard, gotoValidOpcodeGuard, gotoTargetAlignedExpr
         , slliInvalidRegisterGuard, slliGuard
         , srliInvalidRegisterGuard
         , validOpcodeExpr, validRegisterExpr, opcodeEqExpr, pcAlignedExpr
         , Eval.eval] at hen hSrli
  all_goals
    rcases hSrli with ⟨hPcSrli, hOpSrli, hRegsSrli⟩
    simp [hPcSrli, hOpSrli, srliOpcode, haltOpcode, addiOpcode, addOpcode, lbOpcode,
      sbOpcode, beqOpcode, gotoOpcode, slliOpcode, byteWidth, numRegs, opcodeLimit] at hen hRegsSrli

/-- No pre-SRLI transition can be enabled together with SRLI's normal edge. -/
theorem running_preSrli_enabled_not_srli (env : Env Γ) {t : SymbolicTransition Status Γ}
    (hmem : t ∈ runningTransitionsPreSrli)
    (hen : Eval.evalBool env t.label.guard = true)
    (hSrli : Eval.evalBool env srliTransition.label.guard = true) :
    False := by
  simp [runningTransitionsPreSrli] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst t <;>
    simp [ misalignedPcTransition_label_guard, invalidOpcodeTransition_label_guard
         , haltTransition_label_guard
         , addiInvalidRegisterTransition_label_guard, addiTransition_label_guard
         , addInvalidRegisterTransition_label_guard, addTransition_label_guard
         , lbInvalidRegisterTransition_label_guard, lbTransition_label_guard
         , sbInvalidRegisterTransition_label_guard, sbTransition_label_guard
         , beqInvalidRegisterTransition_label_guard, beqMisalignedTargetTransition_label_guard
         , beqTakenTransition_label_guard, beqNotTakenTransition_label_guard
         , gotoMisalignedTargetTransition_label_guard, gotoAlignedTransition_label_guard
         , slliInvalidRegisterTransition_label_guard, slliTransition_label_guard
         , srliTransition_label_guard
         , misalignedPcGuard, invalidOpcodeGuard, haltGuard
         , addiInvalidRegisterGuard, addiGuard
         , addInvalidRegisterGuard, addGuard
         , lbInvalidRegisterGuard, lbGuard
         , sbInvalidRegisterGuard, sbGuard
         , beqInvalidRegisterGuard, beqMisalignedTargetGuard, beqTakenGuard, beqNotTakenGuard
         , beqValidRegisterGuard, beqEqExpr, beqTargetAlignedExpr
         , gotoMisalignedTargetGuard, gotoAlignedGuard, gotoValidOpcodeGuard, gotoTargetAlignedExpr
         , slliInvalidRegisterGuard, slliGuard
         , srliGuard
         , validOpcodeExpr, validRegisterExpr, opcodeEqExpr, pcAlignedExpr
         , Eval.eval] at hen hSrli
  all_goals
    rcases hSrli with ⟨hPcSrli, hOpSrli, hRegsSrli⟩
    simp [hPcSrli, hOpSrli, srliOpcode, haltOpcode, addiOpcode, addOpcode, lbOpcode,
      sbOpcode, beqOpcode, gotoOpcode, slliOpcode, byteWidth, numRegs, opcodeLimit] at hen hRegsSrli

/-- SRLI's malformed-register and normal edges are mutually exclusive. -/
theorem srli_invalid_enabled_not_srli_enabled (env : Env Γ)
    (hInvalid : Eval.evalBool env srliInvalidRegisterTransition.label.guard = true)
    (hValid : Eval.evalBool env srliTransition.label.guard = true) :
    False := by
  simp [ srliInvalidRegisterTransition_label_guard, srliTransition_label_guard
       , srliInvalidRegisterGuard, srliGuard
       , validRegisterExpr, opcodeEqExpr, pcAlignedExpr, Eval.eval] at hInvalid hValid
  rcases hInvalid with ⟨_, _, hInvalidRegs⟩
  rcases hValid with ⟨_, _, hValidA, hValidB⟩
  rcases hInvalidRegs with hInvalidA | hInvalidB
  · simp [hValidA] at hInvalidA
  · simp [hValidB] at hInvalidB

/-- The pre-SRAI running transition bucket has at most one enabled transition. -/
theorem running_enabled_unique_preSrai (env : Env Γ) {t₁ t₂ : SymbolicTransition Status Γ}
    (hmem₁ : t₁ ∈ runningTransitionsPreSrai) (hmem₂ : t₂ ∈ runningTransitionsPreSrai)
    (hen₁ : Eval.evalBool env t₁.label.guard = true)
    (hen₂ : Eval.evalBool env t₂.label.guard = true) :
    t₁ = t₂ := by
  have hsplit₁ : t₁ ∈ runningTransitionsPreSrli ∨
      t₁ = srliInvalidRegisterTransition ∨ t₁ = srliTransition := by
    simpa [runningTransitionsPreSrai] using hmem₁
  have hsplit₂ : t₂ ∈ runningTransitionsPreSrli ∨
      t₂ = srliInvalidRegisterTransition ∨ t₂ = srliTransition := by
    simpa [runningTransitionsPreSrai] using hmem₂
  rcases hsplit₁ with hpre₁ | hnew₁
  · rcases hsplit₂ with hpre₂ | hnew₂
    · exact running_enabled_unique_preSrli env hpre₁ hpre₂ hen₁ hen₂
    · rcases hnew₂ with hsrliInvalid₂ | hsrli₂
      · subst t₂
        exact False.elim (running_preSrli_enabled_not_srliInvalid env hpre₁ hen₁ hen₂)
      · subst t₂
        exact False.elim (running_preSrli_enabled_not_srli env hpre₁ hen₁ hen₂)
  · rcases hnew₁ with hsrliInvalid₁ | hsrli₁
    · subst t₁
      rcases hsplit₂ with hpre₂ | hnew₂
      · exact False.elim (running_preSrli_enabled_not_srliInvalid env hpre₂ hen₂ hen₁)
      · rcases hnew₂ with hsrliInvalid₂ | hsrli₂
        · subst t₂
          rfl
        · subst t₂
          exact False.elim (srli_invalid_enabled_not_srli_enabled env hen₁ hen₂)
    · subst t₁
      rcases hsplit₂ with hpre₂ | hnew₂
      · exact False.elim (running_preSrli_enabled_not_srli env hpre₂ hen₂ hen₁)
      · rcases hnew₂ with hsrliInvalid₂ | hsrli₂
        · subst t₂
          exact False.elim (srli_invalid_enabled_not_srli_enabled env hen₂ hen₁)
        · subst t₂
          rfl

/-- No pre-SRAI transition can be enabled together with SRAI's malformed-register edge. -/
theorem running_preSrai_enabled_not_sraiInvalid (env : Env Γ) {t : SymbolicTransition Status Γ}
    (hmem : t ∈ runningTransitionsPreSrai)
    (hen : Eval.evalBool env t.label.guard = true)
    (hSrai : Eval.evalBool env sraiInvalidRegisterTransition.label.guard = true) :
    False := by
  simp [runningTransitionsPreSrai, runningTransitionsPreSrli] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst t <;>
    simp [ misalignedPcTransition_label_guard, invalidOpcodeTransition_label_guard
         , haltTransition_label_guard
         , addiInvalidRegisterTransition_label_guard, addiTransition_label_guard
         , addInvalidRegisterTransition_label_guard, addTransition_label_guard
         , lbInvalidRegisterTransition_label_guard, lbTransition_label_guard
         , sbInvalidRegisterTransition_label_guard, sbTransition_label_guard
         , beqInvalidRegisterTransition_label_guard, beqMisalignedTargetTransition_label_guard
         , beqTakenTransition_label_guard, beqNotTakenTransition_label_guard
         , gotoMisalignedTargetTransition_label_guard, gotoAlignedTransition_label_guard
         , slliInvalidRegisterTransition_label_guard, slliTransition_label_guard
         , srliInvalidRegisterTransition_label_guard, srliTransition_label_guard
         , sraiInvalidRegisterTransition_label_guard
         , misalignedPcGuard, invalidOpcodeGuard, haltGuard
         , addiInvalidRegisterGuard, addiGuard
         , addInvalidRegisterGuard, addGuard
         , lbInvalidRegisterGuard, lbGuard
         , sbInvalidRegisterGuard, sbGuard
         , beqInvalidRegisterGuard, beqMisalignedTargetGuard, beqTakenGuard, beqNotTakenGuard
         , beqValidRegisterGuard, beqEqExpr, beqTargetAlignedExpr
         , gotoMisalignedTargetGuard, gotoAlignedGuard, gotoValidOpcodeGuard, gotoTargetAlignedExpr
         , slliInvalidRegisterGuard, slliGuard
         , srliInvalidRegisterGuard, srliGuard
         , sraiInvalidRegisterGuard
         , validOpcodeExpr, validRegisterExpr, opcodeEqExpr, pcAlignedExpr
         , Eval.eval] at hen hSrai
  all_goals
    rcases hSrai with ⟨hPcSrai, hOpSrai, hRegsSrai⟩
    simp [hPcSrai, hOpSrai, sraiOpcode, srliOpcode, haltOpcode, addiOpcode, addOpcode, lbOpcode,
      sbOpcode, beqOpcode, gotoOpcode, slliOpcode, byteWidth, numRegs, opcodeLimit] at hen hRegsSrai

/-- No pre-SRAI transition can be enabled together with SRAI's normal edge. -/
theorem running_preSrai_enabled_not_srai (env : Env Γ) {t : SymbolicTransition Status Γ}
    (hmem : t ∈ runningTransitionsPreSrai)
    (hen : Eval.evalBool env t.label.guard = true)
    (hSrai : Eval.evalBool env sraiTransition.label.guard = true) :
    False := by
  simp [runningTransitionsPreSrai, runningTransitionsPreSrli] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst t <;>
    simp [ misalignedPcTransition_label_guard, invalidOpcodeTransition_label_guard
         , haltTransition_label_guard
         , addiInvalidRegisterTransition_label_guard, addiTransition_label_guard
         , addInvalidRegisterTransition_label_guard, addTransition_label_guard
         , lbInvalidRegisterTransition_label_guard, lbTransition_label_guard
         , sbInvalidRegisterTransition_label_guard, sbTransition_label_guard
         , beqInvalidRegisterTransition_label_guard, beqMisalignedTargetTransition_label_guard
         , beqTakenTransition_label_guard, beqNotTakenTransition_label_guard
         , gotoMisalignedTargetTransition_label_guard, gotoAlignedTransition_label_guard
         , slliInvalidRegisterTransition_label_guard, slliTransition_label_guard
         , srliInvalidRegisterTransition_label_guard, srliTransition_label_guard
         , sraiTransition_label_guard
         , misalignedPcGuard, invalidOpcodeGuard, haltGuard
         , addiInvalidRegisterGuard, addiGuard
         , addInvalidRegisterGuard, addGuard
         , lbInvalidRegisterGuard, lbGuard
         , sbInvalidRegisterGuard, sbGuard
         , beqInvalidRegisterGuard, beqMisalignedTargetGuard, beqTakenGuard, beqNotTakenGuard
         , beqValidRegisterGuard, beqEqExpr, beqTargetAlignedExpr
         , gotoMisalignedTargetGuard, gotoAlignedGuard, gotoValidOpcodeGuard, gotoTargetAlignedExpr
         , slliInvalidRegisterGuard, slliGuard
         , srliInvalidRegisterGuard, srliGuard
         , sraiGuard
         , validOpcodeExpr, validRegisterExpr, opcodeEqExpr, pcAlignedExpr
         , Eval.eval] at hen hSrai
  all_goals
    rcases hSrai with ⟨hPcSrai, hOpSrai, hRegsSrai⟩
    simp [hPcSrai, hOpSrai, sraiOpcode, srliOpcode, haltOpcode, addiOpcode, addOpcode, lbOpcode,
      sbOpcode, beqOpcode, gotoOpcode, slliOpcode, byteWidth, numRegs, opcodeLimit] at hen hRegsSrai

/-- SRAI's malformed-register and normal edges are mutually exclusive. -/
theorem srai_invalid_enabled_not_srai_enabled (env : Env Γ)
    (hInvalid : Eval.evalBool env sraiInvalidRegisterTransition.label.guard = true)
    (hValid : Eval.evalBool env sraiTransition.label.guard = true) :
    False := by
  simp [ sraiInvalidRegisterTransition_label_guard, sraiTransition_label_guard
       , sraiInvalidRegisterGuard, sraiGuard
       , validRegisterExpr, opcodeEqExpr, pcAlignedExpr, Eval.eval] at hInvalid hValid
  rcases hInvalid with ⟨_, _, hInvalidRegs⟩
  rcases hValid with ⟨_, _, hValidA, hValidB⟩
  rcases hInvalidRegs with hInvalidA | hInvalidB
  · simp [hValidA] at hInvalidA
  · simp [hValidB] at hInvalidB

/-- At a running configuration, at most one outgoing transition is enabled. -/
theorem running_enabled_unique_preMul (env : Env Γ) {t₁ t₂ : SymbolicTransition Status Γ}
    (hmem₁ : t₁ ∈ runningTransitionsPreMul) (hmem₂ : t₂ ∈ runningTransitionsPreMul)
    (hen₁ : Eval.evalBool env t₁.label.guard = true)
    (hen₂ : Eval.evalBool env t₂.label.guard = true) :
    t₁ = t₂ := by
  have hsplit₁ : t₁ ∈ runningTransitionsPreSrai ∨
      t₁ = sraiInvalidRegisterTransition ∨ t₁ = sraiTransition := by
    simpa [runningTransitionsPreMul] using hmem₁
  have hsplit₂ : t₂ ∈ runningTransitionsPreSrai ∨
      t₂ = sraiInvalidRegisterTransition ∨ t₂ = sraiTransition := by
    simpa [runningTransitionsPreMul] using hmem₂
  rcases hsplit₁ with hpre₁ | hnew₁
  · rcases hsplit₂ with hpre₂ | hnew₂
    · exact running_enabled_unique_preSrai env hpre₁ hpre₂ hen₁ hen₂
    · rcases hnew₂ with hsraiInvalid₂ | hsrai₂
      · subst t₂
        exact False.elim (running_preSrai_enabled_not_sraiInvalid env hpre₁ hen₁ hen₂)
      · subst t₂
        exact False.elim (running_preSrai_enabled_not_srai env hpre₁ hen₁ hen₂)
  · rcases hnew₁ with hsraiInvalid₁ | hsrai₁
    · subst t₁
      rcases hsplit₂ with hpre₂ | hnew₂
      · exact False.elim (running_preSrai_enabled_not_sraiInvalid env hpre₂ hen₂ hen₁)
      · rcases hnew₂ with hsraiInvalid₂ | hsrai₂
        · subst t₂
          rfl
        · subst t₂
          exact False.elim (srai_invalid_enabled_not_srai_enabled env hen₁ hen₂)
    · subst t₁
      rcases hsplit₂ with hpre₂ | hnew₂
      · exact False.elim (running_preSrai_enabled_not_srai env hpre₂ hen₂ hen₁)
      · rcases hnew₂ with hsraiInvalid₂ | hsrai₂
        · subst t₂
          exact False.elim (srai_invalid_enabled_not_srai_enabled env hen₂ hen₁)
        · subst t₂
          rfl

/-- No pre-MUL transition can be enabled together with MUL's malformed-register edge. -/
theorem running_preMul_enabled_not_mulInvalid (env : Env Γ) {t : SymbolicTransition Status Γ}
    (hmem : t ∈ runningTransitionsPreMul)
    (hen : Eval.evalBool env t.label.guard = true)
    (hMul : Eval.evalBool env mulInvalidRegisterTransition.label.guard = true) :
    False := by
  simp [runningTransitionsPreMul, runningTransitionsPreSrai, runningTransitionsPreSrli] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst t <;>
    simp [ misalignedPcTransition_label_guard, invalidOpcodeTransition_label_guard
         , haltTransition_label_guard
         , addiInvalidRegisterTransition_label_guard, addiTransition_label_guard
         , addInvalidRegisterTransition_label_guard, addTransition_label_guard
         , lbInvalidRegisterTransition_label_guard, lbTransition_label_guard
         , sbInvalidRegisterTransition_label_guard, sbTransition_label_guard
         , beqInvalidRegisterTransition_label_guard, beqMisalignedTargetTransition_label_guard
         , beqTakenTransition_label_guard, beqNotTakenTransition_label_guard
         , gotoMisalignedTargetTransition_label_guard, gotoAlignedTransition_label_guard
         , slliInvalidRegisterTransition_label_guard, slliTransition_label_guard
         , srliInvalidRegisterTransition_label_guard, srliTransition_label_guard
         , sraiInvalidRegisterTransition_label_guard, sraiTransition_label_guard
         , mulInvalidRegisterTransition_label_guard
         , misalignedPcGuard, invalidOpcodeGuard, haltGuard
         , addiInvalidRegisterGuard, addiGuard
         , addInvalidRegisterGuard, addGuard
         , lbInvalidRegisterGuard, lbGuard
         , sbInvalidRegisterGuard, sbGuard
         , beqInvalidRegisterGuard, beqMisalignedTargetGuard, beqTakenGuard, beqNotTakenGuard
         , beqValidRegisterGuard, beqEqExpr, beqTargetAlignedExpr
         , gotoMisalignedTargetGuard, gotoAlignedGuard, gotoValidOpcodeGuard, gotoTargetAlignedExpr
         , slliInvalidRegisterGuard, slliGuard
         , srliInvalidRegisterGuard, srliGuard
         , sraiInvalidRegisterGuard, sraiGuard
         , mulInvalidRegisterGuard
         , validOpcodeExpr, validRegisterExpr, opcodeEqExpr, pcAlignedExpr
         , Eval.eval] at hen hMul
  all_goals
    rcases hMul with ⟨hPcMul, hOpMul, hRegsMul⟩
    simp [hPcMul, hOpMul, mulOpcode, sraiOpcode, srliOpcode, haltOpcode, addiOpcode, addOpcode, lbOpcode,
      sbOpcode, beqOpcode, gotoOpcode, slliOpcode, byteWidth, numRegs, opcodeLimit] at hen hRegsMul

/-- No pre-MUL transition can be enabled together with MUL's normal edge. -/
theorem running_preMul_enabled_not_mul (env : Env Γ) {t : SymbolicTransition Status Γ}
    (hmem : t ∈ runningTransitionsPreMul)
    (hen : Eval.evalBool env t.label.guard = true)
    (hMul : Eval.evalBool env mulTransition.label.guard = true) :
    False := by
  simp [runningTransitionsPreMul, runningTransitionsPreSrai, runningTransitionsPreSrli] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst t <;>
    simp [ misalignedPcTransition_label_guard, invalidOpcodeTransition_label_guard
         , haltTransition_label_guard
         , addiInvalidRegisterTransition_label_guard, addiTransition_label_guard
         , addInvalidRegisterTransition_label_guard, addTransition_label_guard
         , lbInvalidRegisterTransition_label_guard, lbTransition_label_guard
         , sbInvalidRegisterTransition_label_guard, sbTransition_label_guard
         , beqInvalidRegisterTransition_label_guard, beqMisalignedTargetTransition_label_guard
         , beqTakenTransition_label_guard, beqNotTakenTransition_label_guard
         , gotoMisalignedTargetTransition_label_guard, gotoAlignedTransition_label_guard
         , slliInvalidRegisterTransition_label_guard, slliTransition_label_guard
         , srliInvalidRegisterTransition_label_guard, srliTransition_label_guard
         , sraiInvalidRegisterTransition_label_guard, sraiTransition_label_guard
         , mulTransition_label_guard
         , misalignedPcGuard, invalidOpcodeGuard, haltGuard
         , addiInvalidRegisterGuard, addiGuard
         , addInvalidRegisterGuard, addGuard
         , lbInvalidRegisterGuard, lbGuard
         , sbInvalidRegisterGuard, sbGuard
         , beqInvalidRegisterGuard, beqMisalignedTargetGuard, beqTakenGuard, beqNotTakenGuard
         , beqValidRegisterGuard, beqEqExpr, beqTargetAlignedExpr
         , gotoMisalignedTargetGuard, gotoAlignedGuard, gotoValidOpcodeGuard, gotoTargetAlignedExpr
         , slliInvalidRegisterGuard, slliGuard
         , srliInvalidRegisterGuard, srliGuard
         , sraiInvalidRegisterGuard, sraiGuard
         , mulGuard
         , validOpcodeExpr, validRegisterExpr, opcodeEqExpr, pcAlignedExpr
         , Eval.eval] at hen hMul
  all_goals
    rcases hMul with ⟨hPcMul, hOpMul, hRegsMul⟩
    simp [hPcMul, hOpMul, mulOpcode, sraiOpcode, srliOpcode, haltOpcode, addiOpcode, addOpcode, lbOpcode,
      sbOpcode, beqOpcode, gotoOpcode, slliOpcode, byteWidth, numRegs, opcodeLimit] at hen hRegsMul

/-- MUL's malformed-register and normal edges are mutually exclusive. -/
theorem mul_invalid_enabled_not_mul_enabled (env : Env Γ)
    (hInvalid : Eval.evalBool env mulInvalidRegisterTransition.label.guard = true)
    (hValid : Eval.evalBool env mulTransition.label.guard = true) :
    False := by
  simp [ mulInvalidRegisterTransition_label_guard, mulTransition_label_guard
       , mulInvalidRegisterGuard, mulGuard
       , validRegisterExpr, opcodeEqExpr, pcAlignedExpr, Eval.eval] at hInvalid hValid
  rcases hInvalid with ⟨_, _, hInvalidRegs⟩
  rcases hValid with ⟨_, _, hValidA, hValidB, hValidC⟩
  rcases hInvalidRegs with hInvalidAB | hInvalidC
  · rcases hInvalidAB with hInvalidA | hInvalidB
    · simp [hValidA] at hInvalidA
    · simp [hValidB] at hInvalidB
  · simp [hValidC] at hInvalidC

/-- At a running configuration, at most one outgoing transition is enabled. -/
theorem running_enabled_unique (env : Env Γ) {t₁ t₂ : SymbolicTransition Status Γ}
    (hmem₁ : t₁ ∈ C.transAt .running) (hmem₂ : t₂ ∈ C.transAt .running)
    (hen₁ : Eval.evalBool env t₁.label.guard = true)
    (hen₂ : Eval.evalBool env t₂.label.guard = true) :
    t₁ = t₂ := by
  have hsplit₁ : t₁ ∈ runningTransitionsPreMul ∨
      t₁ = mulInvalidRegisterTransition ∨ t₁ = mulTransition := by
    simpa [C, runningTransitions] using hmem₁
  have hsplit₂ : t₂ ∈ runningTransitionsPreMul ∨
      t₂ = mulInvalidRegisterTransition ∨ t₂ = mulTransition := by
    simpa [C, runningTransitions] using hmem₂
  rcases hsplit₁ with hpre₁ | hnew₁
  · rcases hsplit₂ with hpre₂ | hnew₂
    · exact running_enabled_unique_preMul env hpre₁ hpre₂ hen₁ hen₂
    · rcases hnew₂ with hmulInvalid₂ | hmul₂
      · subst t₂
        exact False.elim (running_preMul_enabled_not_mulInvalid env hpre₁ hen₁ hen₂)
      · subst t₂
        exact False.elim (running_preMul_enabled_not_mul env hpre₁ hen₁ hen₂)
  · rcases hnew₁ with hmulInvalid₁ | hmul₁
    · subst t₁
      rcases hsplit₂ with hpre₂ | hnew₂
      · exact False.elim (running_preMul_enabled_not_mulInvalid env hpre₂ hen₂ hen₁)
      · rcases hnew₂ with hmulInvalid₂ | hmul₂
        · subst t₂
          rfl
        · subst t₂
          exact False.elim (mul_invalid_enabled_not_mul_enabled env hen₁ hen₂)
    · subst t₁
      rcases hsplit₂ with hpre₂ | hnew₂
      · exact False.elim (running_preMul_enabled_not_mul env hpre₂ hen₂ hen₁)
      · rcases hnew₂ with hmulInvalid₂ | hmul₂
        · subst t₂
          exact False.elim (mul_invalid_enabled_not_mul_enabled env hen₂ hen₁)
        · subst t₂
          rfl

/-- The completed programmable STS has deterministic one-step behavior: two
symbolic LTS steps from the same configuration must reach the same next
configuration. -/
theorem single_step_deterministic {s s₁ s₂ : Config Status Γ}
    {t₁ t₂ : SymbolicTransition Status Γ}
    (h₁ : C.toLTS.Tr s t₁ s₁) (h₂ : C.toLTS.Tr s t₂ s₂) :
    s₁ = s₂ := by
  rcases h₁ with ⟨hmem₁, hden₁⟩
  rcases h₂ with ⟨hmem₂, hden₂⟩
  rcases hden₁ with ⟨_, hguard₁, hnext₁⟩
  rcases hden₂ with ⟨_, hguard₂, hnext₂⟩
  cases s with
  | mk control env =>
    cases control with
    | running =>
      have hsame : t₁ = t₂ := running_enabled_unique env hmem₁ hmem₂ hguard₁ hguard₂
      subst t₂
      rw [← hnext₁, ← hnext₂]
    | halted => simp [C] at hmem₁
    | stuck reason => simp [C] at hmem₁

/-- The executable enabled-edge view is unique whenever it is nonempty. -/
theorem enabled_unique {cfg : Config Status Γ} {t₁ t₂ : SymbolicTransition Status Γ}
    (h₁ : t₁ ∈ enabledTransitions cfg) (h₂ : t₂ ∈ enabledTransitions cfg) :
    t₁ = t₂ := by
  rcases cfg with ⟨control, env⟩
  cases control with
  | running =>
      simp [enabledTransitions] at h₁ h₂
      exact running_enabled_unique env h₁.1 h₂.1 h₁.2 h₂.2
  | halted => simp [enabledTransitions, C] at h₁
  | stuck reason => simp [enabledTransitions, C] at h₁

/-- Trust-basis statement for clients that reason in terms of enabled edges:
terminal configurations have no enabled edges, while running configurations have
at most one enabled edge. -/
theorem enabled_unique_or_terminal (cfg : Config Status Γ) :
    (cfg.control = .halted ∨ ∃ reason, cfg.control = .stuck reason) ∨
      ∀ t₁ t₂ : SymbolicTransition Status Γ,
        t₁ ∈ enabledTransitions cfg → t₂ ∈ enabledTransitions cfg → t₁ = t₂ := by
  cases cfg.control with
  | running =>
      right
      intro t₁ t₂ h₁ h₂
      exact enabled_unique h₁ h₂
  | halted => exact Or.inl (Or.inl rfl)
  | stuck reason => exact Or.inl (Or.inr ⟨reason, rfl⟩)

/-- The misaligned-pc transition targets `stuck misalignedPc` and preserves state. -/
theorem misaligned_pc_stuck (pc : Addr) (regs : Regs) (mem : Mem) :
    misalignedPcTransition.nextConfig (configAt .running pc regs mem) =
      configAt (.stuck .misalignedPc) pc regs mem := rfl

/-- The invalid-opcode transition targets `stuck invalidOpcode` and preserves state. -/
theorem invalid_opcode_stuck (pc : Addr) (regs : Regs) (mem : Mem) :
    invalidOpcodeTransition.nextConfig (configAt .running pc regs mem) =
      configAt (.stuck .invalidOpcode) pc regs mem := rfl

/-- The HALT transition changes only status to halted. -/
theorem halt_frame (pc : Addr) (regs : Regs) (mem : Mem) :
    haltTransition.nextConfig (configAt .running pc regs mem) =
      configAt .halted pc regs mem := rfl

/-- If the current instruction is an aligned HALT, the HALT edge denotes the
running-to-halted step. -/
theorem halt_step_denotes (pc : Addr) (regs : Regs) (mem : Mem)
    (hAlign : pcAligned pc = true) (hOp : opByte mem pc = haltOpcode) :
    haltTransition.denotes (configAt .running pc regs mem) (configAt .halted pc regs mem) := by
  constructor
  · rfl
  · constructor
    · have hAlign' := hAlign
      simp [pcAligned] at hAlign'
      dsimp [haltTransition, haltLabel, labelWithGuard, haltGuard]
      simp [Eval.eval, pcAlignedExpr, opcodeEqExpr, opByteExpr, byteAtPcExpr, pcFieldAddrExpr]
      constructor
      · exact hAlign'
      · exact hOp
    · rfl

theorem addiRdExpr_eval (pc : Addr) (regs : Regs) (mem : Mem) :
    Eval.evalBv (env pc regs mem) addiRdExpr = addiRd mem pc := rfl

theorem addiRs1Expr_eval (pc : Addr) (regs : Regs) (mem : Mem) :
    Eval.evalBv (env pc regs mem) addiRs1Expr = addiRs1 mem pc := rfl

/-- The ADDI malformed-register edge gets stuck and preserves architectural state. -/
theorem invalid_register_stuck_addi (pc : Addr) (regs : Regs) (mem : Mem) :
    addiInvalidRegisterTransition.nextConfig (configAt .running pc regs mem) =
      configAt (.stuck .invalidRegister) pc regs mem := rfl

/-- ADDI advances to the fallthrough pc. -/
theorem addi_pc_fallthrough (pc : Addr) (regs : Regs) (mem : Mem) :
    Env.lookup (addiTransition.nextConfig (configAt .running pc regs mem)).env pcVar =
      fallthroughPc pc := rfl

/-- ADDI does not modify memory. -/
theorem addi_frame_mem (pc : Addr) (regs : Regs) (mem : Mem) :
    Env.lookup (addiTransition.nextConfig (configAt .running pc regs mem)).env memVar = mem := rfl

/-- ADDI with destination x0 leaves the register array extensionally unchanged. -/
theorem addi_x0_destination_ignored (pc : Addr) (regs : Regs) (mem : Mem)
    (hRd : addiRd mem pc = x0) :
    addiRegs regs mem pc = regs := by
  simp [addiRegs, writeReg, hRd]

/-- ADDI reads x0 as zero when its source field names x0. -/
theorem addi_x0_source_reads_zero (pc : Addr) (regs : Regs) (mem : Mem)
    (hRs1 : addiRs1 mem pc = x0) :
    addiValue regs mem pc = sext8to32 (fieldC mem pc) := by
  simp [addiValue, readReg, hRs1, x0]

/-- If the current instruction is a well-formed aligned ADDI, the ADDI edge
denotes the running-to-running update. -/
theorem addi_step_denotes (pc : Addr) (regs : Regs) (mem : Mem)
    (hAlign : pcAligned pc = true)
    (hOp : opByte mem pc = addiOpcode)
    (hRd : validRegisterByte (fieldA mem pc) = true)
    (hRs1 : validRegisterByte (fieldB mem pc) = true) :
    addiTransition.denotes (configAt .running pc regs mem)
      (addiTransition.nextConfig (configAt .running pc regs mem)) := by
  constructor
  · rfl
  · constructor
    · have hAlign' := hAlign
      have hRd' := hRd
      have hRs1' := hRs1
      simp [pcAligned] at hAlign'
      simp [validRegisterByte] at hRd' hRs1'
      dsimp [addiTransition, addiLabel, addiGuard]
      simp [Eval.eval, pcAlignedExpr, opcodeEqExpr, opByteExpr, byteAtPcExpr, pcFieldAddrExpr,
        validRegisterExpr]
      exact ⟨hAlign', hOp, hRd', hRs1'⟩
    · rfl

theorem addRdExpr_eval (pc : Addr) (regs : Regs) (mem : Mem) :
    Eval.evalBv (env pc regs mem) addRdExpr = addRd mem pc := rfl


theorem addRs1Expr_eval (pc : Addr) (regs : Regs) (mem : Mem) :
    Eval.evalBv (env pc regs mem) addRs1Expr = addRs1 mem pc := rfl

theorem addRs2Expr_eval (pc : Addr) (regs : Regs) (mem : Mem) :
    Eval.evalBv (env pc regs mem) addRs2Expr = addRs2 mem pc := rfl

theorem mulRdExpr_eval (pc : Addr) (regs : Regs) (mem : Mem) :
    Eval.evalBv (env pc regs mem) mulRdExpr = mulRd mem pc := rfl

theorem mulRs1Expr_eval (pc : Addr) (regs : Regs) (mem : Mem) :
    Eval.evalBv (env pc regs mem) mulRs1Expr = mulRs1 mem pc := rfl

theorem mulRs2Expr_eval (pc : Addr) (regs : Regs) (mem : Mem) :
    Eval.evalBv (env pc regs mem) mulRs2Expr = mulRs2 mem pc := rfl

theorem mulValueExpr_eval (pc : Addr) (regs : Regs) (mem : Mem) :
    Eval.evalBv (env pc regs mem) mulValueExpr = mulValue regs mem pc := by
  simp [mulValueExpr, readRegExpr, mulRs1Expr, mulRs2Expr, regIndexFromByteExpr,
    fieldBExpr, fieldCExpr, byteAtPcExpr, pcFieldAddrExpr, regsExpr, memExpr,
    pcExpr, env, mulValue, mulRs1, mulRs2, fieldB, fieldC, pcFieldAddr,
    readReg, Eval.eval, Eval.BvBinOp.apply, Eval.memLoad]
  rfl

/-- The ADD malformed-register edge gets stuck and preserves architectural state. -/
theorem invalid_register_stuck_add (pc : Addr) (regs : Regs) (mem : Mem) :
    addInvalidRegisterTransition.nextConfig (configAt .running pc regs mem) =
      configAt (.stuck .invalidRegister) pc regs mem := rfl

/-- ADD advances to the fallthrough pc. -/
theorem add_pc_fallthrough (pc : Addr) (regs : Regs) (mem : Mem) :
    Env.lookup (addTransition.nextConfig (configAt .running pc regs mem)).env pcVar =
      fallthroughPc pc := rfl

/-- ADD does not modify memory. -/
theorem add_frame_mem (pc : Addr) (regs : Regs) (mem : Mem) :
    Env.lookup (addTransition.nextConfig (configAt .running pc regs mem)).env memVar = mem := rfl

/-- ADD with destination x0 leaves the register array extensionally unchanged. -/
theorem add_x0_destination_ignored (pc : Addr) (regs : Regs) (mem : Mem)
    (hRd : addRd mem pc = x0) :
    addRegs regs mem pc = regs := by
  simp [addRegs, writeReg, hRd]

/-- If the current instruction is a well-formed aligned ADD, the ADD edge denotes
the running-to-running update. -/
theorem add_step_denotes (pc : Addr) (regs : Regs) (mem : Mem)
    (hAlign : pcAligned pc = true)
    (hOp : opByte mem pc = addOpcode)
    (hRd : validRegisterByte (fieldA mem pc) = true)
    (hRs1 : validRegisterByte (fieldB mem pc) = true)
    (hRs2 : validRegisterByte (fieldC mem pc) = true) :
    addTransition.denotes (configAt .running pc regs mem)
      (addTransition.nextConfig (configAt .running pc regs mem)) := by
  constructor
  · rfl
  · constructor
    · have hAlign' := hAlign
      have hRd' := hRd
      have hRs1' := hRs1
      have hRs2' := hRs2
      simp [pcAligned] at hAlign'
      dsimp [addTransition, addLabel, addGuard]
      simp [Eval.eval, pcAlignedExpr, opcodeEqExpr, opByteExpr, byteAtPcExpr, pcFieldAddrExpr,
        validRegisterExpr]
      exact ⟨hAlign', hOp, hRd', hRs1', hRs2'⟩
    · rfl

/-- The MUL malformed-register edge gets stuck and preserves architectural state. -/
theorem invalid_register_stuck_mul (pc : Addr) (regs : Regs) (mem : Mem) :
    mulInvalidRegisterTransition.nextConfig (configAt .running pc regs mem) =
      configAt (.stuck .invalidRegister) pc regs mem := rfl

/-- MUL advances to the fallthrough pc. -/
theorem mul_pc_fallthrough (pc : Addr) (regs : Regs) (mem : Mem) :
    Env.lookup (mulTransition.nextConfig (configAt .running pc regs mem)).env pcVar =
      fallthroughPc pc := rfl

/-- MUL does not modify memory. -/
theorem mul_frame_mem (pc : Addr) (regs : Regs) (mem : Mem) :
    Env.lookup (mulTransition.nextConfig (configAt .running pc regs mem)).env memVar = mem := rfl

/-- MUL with destination x0 leaves the register array extensionally unchanged. -/
theorem mul_x0_destination_ignored (pc : Addr) (regs : Regs) (mem : Mem)
    (hRd : mulRd mem pc = x0) :
    mulRegs regs mem pc = regs := by
  simp [mulRegs, writeReg, hRd]

/-- MUL reads x0 as zero when its first source field names x0. -/
theorem mul_x0_source1_reads_zero (pc : Addr) (regs : Regs) (mem : Mem)
    (hRs1 : mulRs1 mem pc = x0) :
    mulValue regs mem pc = 0#32 := by
  simp [mulValue, readReg, hRs1, x0]

/-- MUL reads x0 as zero when its second source field names x0. -/
theorem mul_x0_source2_reads_zero (pc : Addr) (regs : Regs) (mem : Mem)
    (hRs2 : mulRs2 mem pc = x0) :
    mulValue regs mem pc = 0#32 := by
  simp [mulValue, readReg, hRs2, x0]

/-- If the current instruction is a well-formed aligned MUL, the MUL edge denotes
 the running-to-running update. -/
theorem mul_step_denotes (pc : Addr) (regs : Regs) (mem : Mem)
    (hAlign : pcAligned pc = true)
    (hOp : opByte mem pc = mulOpcode)
    (hRd : validRegisterByte (fieldA mem pc) = true)
    (hRs1 : validRegisterByte (fieldB mem pc) = true)
    (hRs2 : validRegisterByte (fieldC mem pc) = true) :
    mulTransition.denotes (configAt .running pc regs mem)
      (mulTransition.nextConfig (configAt .running pc regs mem)) := by
  constructor
  · rfl
  · constructor
    · have hAlign' := hAlign
      have hRd' := hRd
      have hRs1' := hRs1
      have hRs2' := hRs2
      simp [pcAligned] at hAlign'
      dsimp [mulTransition, mulLabel, mulGuard]
      simp [Eval.eval, pcAlignedExpr, opcodeEqExpr, opByteExpr, byteAtPcExpr, pcFieldAddrExpr,
        validRegisterExpr]
      exact ⟨hAlign', hOp, hRd', hRs1', hRs2'⟩
    · rfl

theorem lbRdExpr_eval (pc : Addr) (regs : Regs) (mem : Mem) :
    Eval.evalBv (env pc regs mem) lbRdExpr = lbRd mem pc := rfl

theorem lbRs1Expr_eval (pc : Addr) (regs : Regs) (mem : Mem) :
    Eval.evalBv (env pc regs mem) lbRs1Expr = lbRs1 mem pc := rfl

/-- The LB malformed-register edge gets stuck and preserves architectural state. -/
theorem invalid_register_stuck_lb (pc : Addr) (regs : Regs) (mem : Mem) :
    lbInvalidRegisterTransition.nextConfig (configAt .running pc regs mem) =
      configAt (.stuck .invalidRegister) pc regs mem := rfl

/-- LB advances to the fallthrough pc. -/
theorem lb_pc_fallthrough (pc : Addr) (regs : Regs) (mem : Mem) :
    Env.lookup (lbTransition.nextConfig (configAt .running pc regs mem)).env pcVar =
      fallthroughPc pc := rfl

/-- LB does not modify memory. -/
theorem lb_frame_mem (pc : Addr) (regs : Regs) (mem : Mem) :
    Env.lookup (lbTransition.nextConfig (configAt .running pc regs mem)).env memVar = mem := rfl

/-- LB zero-extends the loaded byte. -/
theorem lb_zero_extends (pc : Addr) (regs : Regs) (mem : Mem) :
    lbValue regs mem pc = zeroExtend8to32 (mem (lbAddr regs mem pc)) := rfl

/-- LB with destination x0 leaves the register array extensionally unchanged. -/
theorem lb_x0_destination_ignored (pc : Addr) (regs : Regs) (mem : Mem)
    (hRd : lbRd mem pc = x0) :
    lbRegs regs mem pc = regs := by
  simp [lbRegs, writeReg, hRd]

/-- If the current instruction is a well-formed aligned LB, the LB edge denotes
the running-to-running update. -/
theorem lb_step_denotes (pc : Addr) (regs : Regs) (mem : Mem)
    (hAlign : pcAligned pc = true)
    (hOp : opByte mem pc = lbOpcode)
    (hRd : validRegisterByte (fieldA mem pc) = true)
    (hRs1 : validRegisterByte (fieldB mem pc) = true) :
    lbTransition.denotes (configAt .running pc regs mem)
      (lbTransition.nextConfig (configAt .running pc regs mem)) := by
  constructor
  · rfl
  · constructor
    · have hAlign' := hAlign
      have hRd' := hRd
      have hRs1' := hRs1
      simp [pcAligned] at hAlign'
      dsimp [lbTransition, lbLabel, lbGuard]
      simp [Eval.eval, pcAlignedExpr, opcodeEqExpr, opByteExpr, byteAtPcExpr, pcFieldAddrExpr,
        validRegisterExpr]
      exact ⟨hAlign', hOp, hRd', hRs1'⟩
    · rfl

theorem sbRs2Expr_eval (pc : Addr) (regs : Regs) (mem : Mem) :
    Eval.evalBv (env pc regs mem) sbRs2Expr = sbRs2 mem pc := rfl


theorem sbRs1Expr_eval (pc : Addr) (regs : Regs) (mem : Mem) :
    Eval.evalBv (env pc regs mem) sbRs1Expr = sbRs1 mem pc := rfl

/-- The SB malformed-register edge gets stuck and preserves architectural state. -/
theorem invalid_register_stuck_sb (pc : Addr) (regs : Regs) (mem : Mem) :
    sbInvalidRegisterTransition.nextConfig (configAt .running pc regs mem) =
      configAt (.stuck .invalidRegister) pc regs mem := rfl

/-- SB advances to the fallthrough pc. -/
theorem sb_pc_fallthrough (pc : Addr) (regs : Regs) (mem : Mem) :
    Env.lookup (sbTransition.nextConfig (configAt .running pc regs mem)).env pcVar =
      fallthroughPc pc := rfl

/-- SB does not modify registers. -/
theorem sb_frame_regs (pc : Addr) (regs : Regs) (mem : Mem) :
    Env.lookup (sbTransition.nextConfig (configAt .running pc regs mem)).env regsVar = regs := rfl

/-- SB stores the low byte of the source register. -/
theorem sb_low8_store (pc : Addr) (regs : Regs) (mem : Mem) :
    (sbMem regs mem pc) (sbAddr regs mem pc) = low8 (readReg regs (sbRs2 mem pc)) := by
  simp [sbMem, sbByte, Eval.memStore]

/-- Store then load at the same address returns the stored low byte zero-extended. -/
theorem sb_store_load_roundtrip (pc : Addr) (regs : Regs) (mem : Mem) :
    zeroExtend8to32 ((sbMem regs mem pc) (sbAddr regs mem pc)) =
      zeroExtend8to32 (low8 (readReg regs (sbRs2 mem pc))) := by
  rw [sb_low8_store]

/-- If the current instruction is a well-formed aligned SB, the SB edge denotes
the running-to-running update. -/
theorem sb_step_denotes (pc : Addr) (regs : Regs) (mem : Mem)
    (hAlign : pcAligned pc = true)
    (hOp : opByte mem pc = sbOpcode)
    (hRs2 : validRegisterByte (fieldA mem pc) = true)
    (hRs1 : validRegisterByte (fieldB mem pc) = true) :
    sbTransition.denotes (configAt .running pc regs mem)
      (sbTransition.nextConfig (configAt .running pc regs mem)) := by
  constructor
  · rfl
  · constructor
    · have hAlign' := hAlign
      have hRs2' := hRs2
      have hRs1' := hRs1
      simp [pcAligned] at hAlign'
      dsimp [sbTransition, sbLabel, sbGuard]
      simp [Eval.eval, pcAlignedExpr, opcodeEqExpr, opByteExpr, byteAtPcExpr, pcFieldAddrExpr,
        validRegisterExpr]
      exact ⟨hAlign', hOp, hRs2', hRs1'⟩
    · rfl

theorem beqRs1Expr_eval (pc : Addr) (regs : Regs) (mem : Mem) :
    Eval.evalBv (env pc regs mem) beqRs1Expr = beqRs1 mem pc := rfl


theorem beqRs2Expr_eval (pc : Addr) (regs : Regs) (mem : Mem) :
    Eval.evalBv (env pc regs mem) beqRs2Expr = beqRs2 mem pc := rfl

/-- The BEQ malformed-register edge gets stuck and preserves architectural state. -/
theorem invalid_register_stuck_beq (pc : Addr) (regs : Regs) (mem : Mem) :
    beqInvalidRegisterTransition.nextConfig (configAt .running pc regs mem) =
      configAt (.stuck .invalidRegister) pc regs mem := rfl

/-- A taken BEQ with misaligned target gets stuck and preserves architectural state. -/
theorem beq_misaligned_target_stuck (pc : Addr) (regs : Regs) (mem : Mem) :
    beqMisalignedTargetTransition.nextConfig (configAt .running pc regs mem) =
      configAt (.stuck .misalignedTarget) pc regs mem := rfl

/-- Taken BEQ sets the pc to the pc-relative target. -/
theorem beq_taken_pc_target (pc : Addr) (regs : Regs) (mem : Mem) :
    Env.lookup (beqTakenTransition.nextConfig (configAt .running pc regs mem)).env pcVar =
      beqTarget mem pc := rfl

/-- Not-taken BEQ advances to the fallthrough pc. -/
theorem beq_not_taken_pc_fallthrough (pc : Addr) (regs : Regs) (mem : Mem) :
    Env.lookup (beqNotTakenTransition.nextConfig (configAt .running pc regs mem)).env pcVar =
      fallthroughPc pc := rfl

/-- BEQ taken update preserves registers. -/
theorem beq_taken_frame_regs (pc : Addr) (regs : Regs) (mem : Mem) :
    Env.lookup (beqTakenTransition.nextConfig (configAt .running pc regs mem)).env regsVar = regs := rfl

/-- BEQ taken update preserves memory. -/
theorem beq_taken_frame_mem (pc : Addr) (regs : Regs) (mem : Mem) :
    Env.lookup (beqTakenTransition.nextConfig (configAt .running pc regs mem)).env memVar = mem := rfl

/-- BEQ not-taken update preserves registers. -/
theorem beq_not_taken_frame_regs (pc : Addr) (regs : Regs) (mem : Mem) :
    Env.lookup (beqNotTakenTransition.nextConfig (configAt .running pc regs mem)).env regsVar = regs := rfl

/-- BEQ not-taken update preserves memory. -/
theorem beq_not_taken_frame_mem (pc : Addr) (regs : Regs) (mem : Mem) :
    Env.lookup (beqNotTakenTransition.nextConfig (configAt .running pc regs mem)).env memVar = mem := rfl

/-- If the current instruction is a well-formed aligned BEQ with equal operands
and an aligned target, the taken edge denotes the running-to-running jump. -/
theorem beq_taken_step_denotes (pc : Addr) (regs : Regs) (mem : Mem)
    (hAlign : pcAligned pc = true)
    (hOp : opByte mem pc = beqOpcode)
    (hRs1 : validRegisterByte (fieldA mem pc) = true)
    (hRs2 : validRegisterByte (fieldB mem pc) = true)
    (hEq : readReg regs (beqRs1 mem pc) = readReg regs (beqRs2 mem pc))
    (hTarget : pcAligned (beqTarget mem pc) = true) :
    beqTakenTransition.denotes (configAt .running pc regs mem)
      (beqTakenTransition.nextConfig (configAt .running pc regs mem)) := by
  constructor
  · rfl
  · constructor
    · have hAlign' := hAlign
      have hRs1' := hRs1
      have hRs2' := hRs2
      have hOp' := hOp
      have hEq' := hEq
      have hTarget' := hTarget
      simp [pcAligned] at hAlign' hTarget'
      simp [opByte, pcFieldAddr] at hOp'
      simp [readReg, beqRs1, beqRs2, regIndexFromByte, fieldA, fieldB, pcFieldAddr] at hEq'
      dsimp [beqTakenTransition, beqTakenLabel, beqTakenGuard, beqValidRegisterGuard,
          beqEqExpr, beqTargetAlignedExpr]
      simp [Eval.eval, pcAlignedExpr, opcodeEqExpr, opByteExpr, byteAtPcExpr,
          pcFieldAddrExpr, validRegisterExpr, readRegExpr, beqRs1Expr, beqRs2Expr,
          regIndexFromByteExpr, beqTargetExpr, fieldAExpr, fieldBExpr, fieldCExpr,
          pcExpr, regsExpr, memExpr, pcVar, regsVar, memVar, configAt, env,
          Eval.BvBinOp.apply]
      exact ⟨⟨hAlign', hOp', hRs1', hRs2'⟩, hEq', hTarget'⟩
    · rfl

/-- If the current instruction is a well-formed aligned BEQ with unequal operands,
the not-taken edge denotes the fallthrough step. -/
theorem beq_not_taken_step_denotes (pc : Addr) (regs : Regs) (mem : Mem)
    (hAlign : pcAligned pc = true)
    (hOp : opByte mem pc = beqOpcode)
    (hRs1 : validRegisterByte (fieldA mem pc) = true)
    (hRs2 : validRegisterByte (fieldB mem pc) = true)
    (hNe : readReg regs (beqRs1 mem pc) ≠ readReg regs (beqRs2 mem pc)) :
    beqNotTakenTransition.denotes (configAt .running pc regs mem)
      (beqNotTakenTransition.nextConfig (configAt .running pc regs mem)) := by
  constructor
  · rfl
  · constructor
    · have hAlign' := hAlign
      have hRs1' := hRs1
      have hRs2' := hRs2
      have hOp' := hOp
      have hNe' := hNe
      simp [pcAligned] at hAlign'
      simp [opByte, pcFieldAddr] at hOp'
      simp [readReg, beqRs1, beqRs2, regIndexFromByte, fieldA, fieldB, pcFieldAddr] at hNe'
      dsimp [beqNotTakenTransition, beqNotTakenLabel, beqNotTakenGuard,
          beqValidRegisterGuard, beqEqExpr]
      simp [Eval.eval, pcAlignedExpr, opcodeEqExpr, opByteExpr, byteAtPcExpr,
          pcFieldAddrExpr, validRegisterExpr, readRegExpr, beqRs1Expr, beqRs2Expr,
          regIndexFromByteExpr, fieldAExpr, fieldBExpr, pcExpr, regsExpr, memExpr,
          pcVar, regsVar, memVar, configAt, env,
          Eval.BvBinOp.apply]
      exact ⟨⟨hAlign', hOp', hRs1', hRs2'⟩, hNe'⟩
    · rfl

/-- If a well-formed aligned BEQ is taken to a misaligned target, the
misaligned-target edge denotes the stuck step. -/
theorem beq_misaligned_target_step_denotes (pc : Addr) (regs : Regs) (mem : Mem)
    (hAlign : pcAligned pc = true)
    (hOp : opByte mem pc = beqOpcode)
    (hRs1 : validRegisterByte (fieldA mem pc) = true)
    (hRs2 : validRegisterByte (fieldB mem pc) = true)
    (hEq : readReg regs (beqRs1 mem pc) = readReg regs (beqRs2 mem pc))
    (hTarget : pcAligned (beqTarget mem pc) = false) :
    beqMisalignedTargetTransition.denotes (configAt .running pc regs mem)
      (beqMisalignedTargetTransition.nextConfig (configAt .running pc regs mem)) := by
  constructor
  · rfl
  · constructor
    · have hAlign' := hAlign
      have hRs1' := hRs1
      have hRs2' := hRs2
      have hOp' := hOp
      have hEq' := hEq
      have hTarget' := hTarget
      simp [pcAligned] at hAlign'
      simp [pcAligned, beqTarget, fieldC, pcFieldAddr, sext8to32] at hTarget'
      simp [opByte, pcFieldAddr] at hOp'
      simp [readReg, beqRs1, beqRs2, regIndexFromByte, fieldA, fieldB, pcFieldAddr] at hEq'
      dsimp [beqMisalignedTargetTransition, beqMisalignedTargetLabel, labelWithGuard,
          beqMisalignedTargetGuard, beqValidRegisterGuard, beqEqExpr, beqTargetAlignedExpr]
      simp [Eval.eval, pcAlignedExpr, opcodeEqExpr, opByteExpr, byteAtPcExpr,
          pcFieldAddrExpr, validRegisterExpr, readRegExpr, beqRs1Expr, beqRs2Expr,
          regIndexFromByteExpr, beqTargetExpr, fieldAExpr, fieldBExpr, fieldCExpr,
          pcExpr, regsExpr, memExpr, pcVar, regsVar, memVar, configAt, env,
          Eval.BvBinOp.apply]
      exact ⟨⟨hAlign', hOp', hRs1', hRs2'⟩, hEq', of_decide_eq_false hTarget'⟩
    · rfl

theorem gotoPayloadExpr_eval (pc : Addr) (regs : Regs) (mem : Mem) :
    Eval.evalBv (env pc regs mem) gotoPayloadExpr = gotoPayload mem pc := rfl

theorem gotoTargetExpr_eval (pc : Addr) (regs : Regs) (mem : Mem) :
    Eval.evalBv (env pc regs mem) gotoTargetExpr = gotoTarget mem pc := rfl

/-- GOTO with misaligned target gets stuck and preserves architectural state. -/
theorem goto_misaligned_target_stuck (pc : Addr) (regs : Regs) (mem : Mem) :
    gotoMisalignedTargetTransition.nextConfig (configAt .running pc regs mem) =
      configAt (.stuck .misalignedTarget) pc regs mem := rfl

/-- GOTO with aligned target sets the pc to the pc-relative 24-bit target. -/
theorem goto_aligned_pc_target (pc : Addr) (regs : Regs) (mem : Mem) :
    Env.lookup (gotoAlignedTransition.nextConfig (configAt .running pc regs mem)).env pcVar =
      gotoTarget mem pc := rfl

/-- GOTO aligned update preserves registers. -/
theorem goto_aligned_frame_regs (pc : Addr) (regs : Regs) (mem : Mem) :
    Env.lookup (gotoAlignedTransition.nextConfig (configAt .running pc regs mem)).env regsVar = regs := rfl

/-- GOTO aligned update preserves memory. -/
theorem goto_aligned_frame_mem (pc : Addr) (regs : Regs) (mem : Mem) :
    Env.lookup (gotoAlignedTransition.nextConfig (configAt .running pc regs mem)).env memVar = mem := rfl

/-- If the current instruction is an aligned GOTO with aligned target, the GOTO
edge denotes the running-to-running jump. -/
theorem goto_aligned_step_denotes (pc : Addr) (regs : Regs) (mem : Mem)
    (hAlign : pcAligned pc = true)
    (hOp : opByte mem pc = gotoOpcode)
    (hTarget : pcAligned (gotoTarget mem pc) = true) :
    gotoAlignedTransition.denotes (configAt .running pc regs mem)
      (gotoAlignedTransition.nextConfig (configAt .running pc regs mem)) := by
  constructor
  · rfl
  · constructor
    · have hAlign' := hAlign
      have hOp' := hOp
      have hTarget' := hTarget
      simp [pcAligned] at hAlign' hTarget'
      simp [opByte, pcFieldAddr] at hOp'
      simp [gotoTarget, gotoPayload, pack24, sext24to32, fieldA, fieldB, fieldC,
        pcFieldAddr] at hTarget'
      dsimp [gotoAlignedTransition, gotoAlignedLabel, gotoAlignedGuard,
        gotoValidOpcodeGuard, gotoTargetAlignedExpr]
      simp [Eval.eval, pcAlignedExpr, opcodeEqExpr, opByteExpr, byteAtPcExpr,
        pcFieldAddrExpr, gotoTargetExpr, gotoPayloadExpr, pack24Expr, sext24to32Expr,
        fieldAExpr, fieldBExpr, fieldCExpr, pcExpr, memExpr,
        pcVar, memVar, configAt, env, Eval.BvBinOp.apply]
      exact ⟨⟨hAlign', hOp'⟩, hTarget'⟩
    · rfl

/-- If an aligned GOTO targets a misaligned pc, the misaligned-target edge
denotes the stuck step. -/
theorem goto_misaligned_target_step_denotes (pc : Addr) (regs : Regs) (mem : Mem)
    (hAlign : pcAligned pc = true)
    (hOp : opByte mem pc = gotoOpcode)
    (hTarget : pcAligned (gotoTarget mem pc) = false) :
    gotoMisalignedTargetTransition.denotes (configAt .running pc regs mem)
      (gotoMisalignedTargetTransition.nextConfig (configAt .running pc regs mem)) := by
  constructor
  · rfl
  · constructor
    · have hAlign' := hAlign
      have hOp' := hOp
      have hTarget' := hTarget
      simp [pcAligned] at hAlign'
      simp [opByte, pcFieldAddr] at hOp'
      simp [pcAligned, gotoTarget, gotoPayload, pack24, sext24to32, fieldA, fieldB, fieldC,
        pcFieldAddr] at hTarget'
      dsimp [gotoMisalignedTargetTransition, gotoMisalignedTargetLabel, labelWithGuard,
        gotoMisalignedTargetGuard, gotoValidOpcodeGuard, gotoTargetAlignedExpr]
      simp [Eval.eval, pcAlignedExpr, opcodeEqExpr, opByteExpr, byteAtPcExpr,
        pcFieldAddrExpr, gotoTargetExpr, gotoPayloadExpr, pack24Expr, sext24to32Expr,
        fieldAExpr, fieldBExpr, fieldCExpr, pcExpr, memExpr,
        pcVar, memVar, configAt, env, Eval.BvBinOp.apply]
      exact ⟨⟨hAlign', hOp'⟩, of_decide_eq_false hTarget'⟩
    · rfl

/-- x0 always reads as zero. -/
theorem read_x0_zero (regs : Regs) : readReg regs x0 = 0#32 := by
  simp [readReg, x0]

/-- Writes to x0 are ignored extensionally. -/
theorem write_x0_noop (regs : Regs) (value : Word) : writeReg regs x0 value = regs := by
  simp [writeReg, x0]

/-- Reading a nonzero register after writing it returns the written value. -/
theorem read_write_same_nonzero (regs : Regs) (idx : RegIndex) (value : Word)
    (hidx : idx ≠ x0) : readReg (writeReg regs idx value) idx = value := by
  simp [readReg, writeReg, Eval.memStore, hidx]

/-- Reading any other register after a nonzero write is unchanged. -/
theorem read_write_other (regs : Regs) (idx other : RegIndex) (value : Word)
    (hidx : idx ≠ x0) (hother : other ≠ idx) :
    readReg (writeReg regs idx value) other = readReg regs other := by
  by_cases hzero : other = x0
  · simp [readReg, hzero]
  · simp [readReg, writeReg, Eval.memStore, hidx, hzero, hother]

example : validRegisterByte 0#8 = true := by native_decide
example : validRegisterByte 7#8 = true := by native_decide
example : validRegisterByte 8#8 = false := by native_decide
example : validRegisterByte 255#8 = false := by native_decide

example : byteToRegIndex? 0#8 = some 0#3 := by native_decide
example : byteToRegIndex? 7#8 = some 7#3 := by native_decide
example : byteToRegIndex? 8#8 = none := by native_decide
example : byteToRegIndex? 255#8 = none := by native_decide

example : readReg zeroRegs x0 = 0#32 := by native_decide
example : readReg (writeReg zeroRegs 1#3 41#32) 1#3 = 41#32 := by native_decide
example : readReg (writeReg zeroRegs x0 41#32) x0 = 0#32 := by native_decide
example : readReg (writeReg zeroRegs x0 41#32) 1#3 = 0#32 := by native_decide

example : pcAligned 0#32 = true := by native_decide
example : pcAligned 4#32 = true := by native_decide
example : pcAligned 1#32 = false := by native_decide
example : fallthroughPc 0#32 = 4#32 := by native_decide
example : fallthroughPc 0xfffffffc#32 = 0#32 := by native_decide

/-- Four-byte instruction alignment is preserved by the fallthrough pc helper. -/
theorem pcAligned_fallthroughPc (pc : Addr) (h : pcAligned pc = true) :
    pcAligned (fallthroughPc pc) = true := by
  simp only [pcAligned, fallthroughPc, alignmentMask, decide_eq_true_eq] at h ⊢
  bv_decide

example : Env.lookup (env 12#32 zeroRegs zeroMem) pcVar = 12#32 := by native_decide
example : Env.lookup (env 12#32 zeroRegs zeroMem) regsVar 1#3 = 0#32 := by native_decide
example : Env.lookup (env 12#32 zeroRegs zeroMem) memVar 9#32 = 0#8 := by native_decide


theorem slliRdExpr_eval (pc : Addr) (regs : Regs) (mem : Mem) :
    Eval.evalBv (env pc regs mem) slliRdExpr = slliRd mem pc := rfl

theorem slliRs1Expr_eval (pc : Addr) (regs : Regs) (mem : Mem) :
    Eval.evalBv (env pc regs mem) slliRs1Expr = slliRs1 mem pc := rfl

theorem slliValueExpr_eval (pc : Addr) (regs : Regs) (mem : Mem) :
    Eval.evalBv (env pc regs mem) slliValueExpr = slliValue regs mem pc := by
  simp [slliValueExpr, slliShamt32Expr, shamt32Expr, shamt5Expr, readRegExpr,
    slliRs1Expr, regIndexFromByteExpr, fieldBExpr, fieldCExpr, byteAtPcExpr,
    pcFieldAddrExpr, regsExpr, memExpr, pcExpr, env, slliValue, slliRs1,
    slliShamt32, shamt32, shamt5, fieldB, fieldC, pcFieldAddr, readReg,
    Eval.eval, Eval.BvBinOp.apply, Eval.memLoad]
  rfl

/-- The SLLI malformed-register edge gets stuck and preserves architectural state. -/
theorem invalid_register_stuck_slli (pc : Addr) (regs : Regs) (mem : Mem) :
    slliInvalidRegisterTransition.nextConfig (configAt .running pc regs mem) =
      configAt (.stuck .invalidRegister) pc regs mem := rfl

/-- SLLI advances to the fallthrough pc. -/
theorem slli_pc_fallthrough (pc : Addr) (regs : Regs) (mem : Mem) :
    Env.lookup (slliTransition.nextConfig (configAt .running pc regs mem)).env pcVar =
      fallthroughPc pc := rfl

/-- SLLI does not modify memory. -/
theorem slli_frame_mem (pc : Addr) (regs : Regs) (mem : Mem) :
    Env.lookup (slliTransition.nextConfig (configAt .running pc regs mem)).env memVar = mem := rfl

/-- SLLI with destination x0 leaves the register array extensionally unchanged. -/
theorem slli_x0_destination_ignored (pc : Addr) (regs : Regs) (mem : Mem)
    (hRd : slliRd mem pc = x0) :
    slliRegs regs mem pc = regs := by
  simp [slliRegs, writeReg, hRd]

/-- SLLI reads x0 as zero when its source field names x0. -/
theorem slli_x0_source_reads_zero (pc : Addr) (regs : Regs) (mem : Mem)
    (hRs1 : slliRs1 mem pc = x0) :
    slliValue regs mem pc = 0#32 := by
  simp [slliValue, readReg, hRs1, x0]

/-- If the current instruction is a well-formed aligned SLLI, the SLLI edge
denotes the running-to-running update. -/
theorem slli_step_denotes (pc : Addr) (regs : Regs) (mem : Mem)
    (hAlign : pcAligned pc = true)
    (hOp : opByte mem pc = slliOpcode)
    (hRd : validRegisterByte (fieldA mem pc) = true)
    (hRs1 : validRegisterByte (fieldB mem pc) = true) :
    slliTransition.denotes (configAt .running pc regs mem)
      (slliTransition.nextConfig (configAt .running pc regs mem)) := by
  constructor
  · rfl
  · constructor
    · have hAlign' := hAlign
      have hRd' := hRd
      have hRs1' := hRs1
      simp [pcAligned] at hAlign'
      simp [validRegisterByte] at hRd' hRs1'
      dsimp [slliTransition, slliLabel, slliGuard]
      simp [Eval.eval, pcAlignedExpr, opcodeEqExpr, opByteExpr, byteAtPcExpr,
        pcFieldAddrExpr, validRegisterExpr]
      exact ⟨hAlign', hOp, hRd', hRs1'⟩
    · rfl

/-- If the current instruction is a well-formed aligned SRLI, the SRLI edge
denotes the running-to-running update. -/
theorem srli_step_denotes (pc : Addr) (regs : Regs) (mem : Mem)
    (hAlign : pcAligned pc = true)
    (hOp : opByte mem pc = srliOpcode)
    (hRd : validRegisterByte (fieldA mem pc) = true)
    (hRs1 : validRegisterByte (fieldB mem pc) = true) :
    srliTransition.denotes (configAt .running pc regs mem)
      (srliTransition.nextConfig (configAt .running pc regs mem)) := by
  constructor
  · rfl
  · constructor
    · have hAlign' := hAlign
      have hRd' := hRd
      have hRs1' := hRs1
      simp [pcAligned] at hAlign'
      simp [validRegisterByte] at hRd' hRs1'
      dsimp [srliTransition, srliLabel, srliGuard]
      simp [Eval.eval, pcAlignedExpr, opcodeEqExpr, opByteExpr, byteAtPcExpr,
        pcFieldAddrExpr, validRegisterExpr]
      exact ⟨hAlign', hOp, hRd', hRs1'⟩
    · rfl

/-- If the current instruction is a well-formed aligned SRAI, the SRAI edge
denotes the running-to-running update. -/
theorem srai_step_denotes (pc : Addr) (regs : Regs) (mem : Mem)
    (hAlign : pcAligned pc = true)
    (hOp : opByte mem pc = sraiOpcode)
    (hRd : validRegisterByte (fieldA mem pc) = true)
    (hRs1 : validRegisterByte (fieldB mem pc) = true) :
    sraiTransition.denotes (configAt .running pc regs mem)
      (sraiTransition.nextConfig (configAt .running pc regs mem)) := by
  constructor
  · rfl
  · constructor
    · have hAlign' := hAlign
      have hRd' := hRd
      have hRs1' := hRs1
      simp [pcAligned] at hAlign'
      simp [validRegisterByte] at hRd' hRs1'
      dsimp [sraiTransition, sraiLabel, sraiGuard]
      simp [Eval.eval, pcAlignedExpr, opcodeEqExpr, opByteExpr, byteAtPcExpr,
        pcFieldAddrExpr, validRegisterExpr]
      exact ⟨hAlign', hOp, hRd', hRs1'⟩
    · rfl

example : (configAt Status.running 0#32 zeroRegs zeroMem).control = Status.running := rfl

example : haltOpcode = 0x00#8 := by native_decide
example : addiOpcode = 0x01#8 := by native_decide
example : addOpcode = 0x02#8 := by native_decide
example : lbOpcode = 0x03#8 := by native_decide
example : sbOpcode = 0x04#8 := by native_decide
example : beqOpcode = 0x05#8 := by native_decide
example : gotoOpcode = 0x06#8 := by native_decide
example : slliOpcode = 0x07#8 := by native_decide
example : srliOpcode = 0x08#8 := by native_decide
example : sraiOpcode = 0x09#8 := by native_decide
example : mulOpcode = 0x0a#8 := by native_decide

example : opcodeLimit = 11 := rfl

example : validOpcodeByte haltOpcode = true := by native_decide
example : validOpcodeByte addiOpcode = true := by native_decide
example : validOpcodeByte addOpcode = true := by native_decide
example : validOpcodeByte lbOpcode = true := by native_decide
example : validOpcodeByte sbOpcode = true := by native_decide
example : validOpcodeByte beqOpcode = true := by native_decide
example : validOpcodeByte gotoOpcode = true := by native_decide
example : validOpcodeByte slliOpcode = true := by native_decide
example : validOpcodeByte srliOpcode = true := by native_decide
example : validOpcodeByte sraiOpcode = true := by native_decide
example : validOpcodeByte mulOpcode = true := by native_decide
example : validOpcodeByte 0x0b#8 = false := by native_decide
example : validOpcodeByte 0xff#8 = false := by native_decide

example : sext8to32 0x00#8 = 0x00000000#32 := by native_decide
example : sext8to32 0x04#8 = 0x00000004#32 := by native_decide
example : sext8to32 0x7f#8 = 0x0000007f#32 := by native_decide
example : sext8to32 0x80#8 = 0xffffff80#32 := by native_decide
example : sext8to32 0xfc#8 = 0xfffffffc#32 := by native_decide
example : sext8to32 0xff#8 = 0xffffffff#32 := by native_decide

example : pack24 0x3c#8 0x02#8 0x00#8 = 0x00023c#24 := by native_decide
example : sext24to32 (pack24 0x04#8 0x00#8 0x00#8) = 0x00000004#32 := by native_decide
example : sext24to32 (pack24 0x3c#8 0x02#8 0x00#8) = 0x0000023c#32 := by native_decide
example : sext24to32 (pack24 0xfc#8 0xff#8 0xff#8) = 0xfffffffc#32 := by native_decide
example : sext24to32 (pack24 0x00#8 0x00#8 0x80#8) = 0xff800000#32 := by native_decide
example : sext24to32 (pack24 0xff#8 0xff#8 0x7f#8) = 0x007fffff#32 := by native_decide

example : zeroExtend8to32 0xff#8 = 0x000000ff#32 := by native_decide
example : low8 0x123456ab#32 = 0xab#8 := by native_decide

example : shamt5 0x20#8 = 0#5 := by native_decide
example : shamt5 0xff#8 = 31#5 := by native_decide
example : shamt32 0x20#8 = 0#32 := by native_decide
example : shamt32 0xff#8 = 31#32 := by native_decide
example : ((1#32 : Word) <<< shamt32 0x08#8) = 0x00000100#32 := by native_decide
example : ((1#32 : Word) <<< shamt32 0x20#8) = 1#32 := by native_decide
example : ((1#32 : Word) <<< shamt32 0xff#8) = 0x80000000#32 := by native_decide
example : ((0x80000000#32 : Word) >>> shamt32 0x08#8) = 0x00800000#32 := by native_decide
example : ((0x80000000#32 : Word) >>> shamt32 0x20#8) = 0x80000000#32 := by native_decide
example : ((0x80000000#32 : Word) >>> shamt32 0xff#8) = 0x00000001#32 := by native_decide
example : BitVec.sshiftRight' (0x80000000#32 : Word) (shamt32 0x08#8) = 0xff800000#32 := by native_decide
example : BitVec.sshiftRight' (0x80000000#32 : Word) (shamt32 0x20#8) = 0x80000000#32 := by native_decide
example : BitVec.sshiftRight' (0x80000000#32 : Word) (shamt32 0xff#8) = 0xffffffff#32 := by native_decide
example : BitVec.sshiftRight' (0x7fffffff#32 : Word) (shamt32 0xff#8) = 0#32 := by native_decide

/-- Concrete memory image with one four-byte instruction at address zero. -/
def instrMemAtZero (op a b c : Byte) : Mem :=
  fun addr =>
    if addr = 0#32 then op
    else if addr = 1#32 then a
    else if addr = 2#32 then b
    else if addr = 3#32 then c
    else 0#8

/-- Concrete memory image with one four-byte instruction at an arbitrary address. -/
def instrMemAt (base : Addr) (op a b c : Byte) : Mem :=
  fun addr =>
    if addr = base then op
    else if addr = base + 1#32 then a
    else if addr = base + 2#32 then b
    else if addr = base + 3#32 then c
    else 0#8

def addiMinusOneMem : Mem :=
  instrMemAtZero addiOpcode 1#8 0#8 0xff#8

def addiFortyOneMem : Mem :=
  instrMemAtZero addiOpcode 1#8 0#8 41#8

def addiX0DestinationMem : Mem :=
  instrMemAtZero addiOpcode 0#8 0#8 41#8

def addiDecrementMem : Mem :=
  instrMemAtZero addiOpcode 1#8 1#8 0xff#8

def addiInvalidRegisterMem : Mem :=
  instrMemAtZero addiOpcode 8#8 0#8 0#8

def addSimpleMem : Mem :=
  instrMemAtZero addOpcode 3#8 1#8 2#8

def addX0DestinationMem : Mem :=
  instrMemAtZero addOpcode 0#8 1#8 2#8

def addWraparoundMem : Mem :=
  instrMemAtZero addOpcode 1#8 1#8 2#8

def addInvalidRegisterMem : Mem :=
  instrMemAtZero addOpcode 1#8 8#8 2#8

def mulSimpleMem : Mem :=
  instrMemAtZero mulOpcode 3#8 1#8 2#8

def mulX0DestinationMem : Mem :=
  instrMemAtZero mulOpcode 0#8 1#8 2#8

def mulWraparoundMem : Mem :=
  instrMemAtZero mulOpcode 1#8 1#8 2#8

def mulX0SourceMem : Mem :=
  instrMemAtZero mulOpcode 3#8 0#8 2#8

def mulInvalidRegisterMem : Mem :=
  instrMemAtZero mulOpcode 1#8 8#8 2#8

def memWithByte (base : Mem) (addr : Addr) (value : Byte) : Mem :=
  Eval.memStore base addr value

def lbByteFFMem : Mem :=
  memWithByte (instrMemAtZero lbOpcode 1#8 2#8 0#8) 20#32 0xff#8

def lbPositiveOffsetMem : Mem :=
  memWithByte (instrMemAtZero lbOpcode 1#8 2#8 5#8) 25#32 0x2a#8

def lbNegativeOffsetMem : Mem :=
  memWithByte (instrMemAtZero lbOpcode 1#8 2#8 0xff#8) 19#32 0x33#8

def lbWraparoundAddrMem : Mem :=
  memWithByte (instrMemAtZero lbOpcode 1#8 2#8 1#8) 0#32 0x44#8

def lbX0DestinationMem : Mem :=
  memWithByte (instrMemAtZero lbOpcode 0#8 2#8 0#8) 20#32 0xaa#8

def lbInvalidRegisterMem : Mem :=
  instrMemAtZero lbOpcode 8#8 2#8 0#8

def sbLow8StoreMem : Mem :=
  instrMemAtZero sbOpcode 1#8 2#8 0#8

def sbNegativeOffsetMem : Mem :=
  instrMemAtZero sbOpcode 1#8 2#8 0xff#8

def sbWraparoundAddrMem : Mem :=
  instrMemAtZero sbOpcode 1#8 2#8 1#8

def sbInvalidRegisterMem : Mem :=
  instrMemAtZero sbOpcode 1#8 8#8 0#8

def beqTakenMem : Mem :=
  instrMemAtZero beqOpcode 1#8 2#8 8#8

def beqMisalignedTargetMem : Mem :=
  instrMemAtZero beqOpcode 1#8 2#8 2#8

def beqNegativeOffsetMem : Mem :=
  instrMemAt 4#32 beqOpcode 1#8 2#8 0xfc#8

def beqInvalidRegisterMem : Mem :=
  instrMemAtZero beqOpcode 8#8 2#8 0#8

def gotoForwardMem : Mem :=
  instrMemAtZero gotoOpcode 0x3c#8 0x02#8 0x00#8

def gotoNegativeMem : Mem :=
  instrMemAt 4#32 gotoOpcode 0xfc#8 0xff#8 0xff#8

def gotoMisalignedTargetMem : Mem :=
  instrMemAtZero gotoOpcode 0x02#8 0x00#8 0x00#8

def slliByEightMem : Mem :=
  instrMemAtZero slliOpcode 2#8 1#8 8#8

def slliMaskedZeroMem : Mem :=
  instrMemAtZero slliOpcode 2#8 1#8 0x20#8

def slliMaskedThirtyOneMem : Mem :=
  instrMemAtZero slliOpcode 2#8 1#8 0xff#8

def slliX0DestinationMem : Mem :=
  instrMemAtZero slliOpcode 0#8 1#8 8#8

def slliX0SourceMem : Mem :=
  instrMemAtZero slliOpcode 2#8 0#8 8#8

def slliInvalidRegisterMem : Mem :=
  instrMemAtZero slliOpcode 8#8 1#8 0#8

def srliByEightMem : Mem :=
  instrMemAtZero srliOpcode 2#8 1#8 8#8

def srliMaskedZeroMem : Mem :=
  instrMemAtZero srliOpcode 2#8 1#8 0x20#8

def srliMaskedThirtyOneMem : Mem :=
  instrMemAtZero srliOpcode 2#8 1#8 0xff#8

def srliX0DestinationMem : Mem :=
  instrMemAtZero srliOpcode 0#8 1#8 8#8

def srliX0SourceMem : Mem :=
  instrMemAtZero srliOpcode 2#8 0#8 8#8

def srliInvalidRegisterMem : Mem :=
  instrMemAtZero srliOpcode 8#8 1#8 0#8

def sraiByEightMem : Mem :=
  instrMemAtZero sraiOpcode 2#8 1#8 8#8

def sraiMaskedZeroMem : Mem :=
  instrMemAtZero sraiOpcode 2#8 1#8 0x20#8

def sraiMaskedThirtyOneMem : Mem :=
  instrMemAtZero sraiOpcode 2#8 1#8 0xff#8

def sraiPositiveMaskedThirtyOneMem : Mem :=
  instrMemAtZero sraiOpcode 2#8 1#8 0xff#8

def sraiX0DestinationMem : Mem :=
  instrMemAtZero sraiOpcode 0#8 1#8 8#8

def sraiX0SourceMem : Mem :=
  instrMemAtZero sraiOpcode 2#8 0#8 8#8

def sraiInvalidRegisterMem : Mem :=
  instrMemAtZero sraiOpcode 8#8 1#8 0#8

def rawHaltWithTrailingBytesMem : Mem :=
  instrMemAtZero haltOpcode 0xaa#8 0xbb#8 0xcc#8

def invalidOpcodeMem : Mem :=
  instrMemAtZero 0xff#8 0#8 0#8 0#8

example : opByte addiMinusOneMem 0#32 = addiOpcode := by native_decide
example : fieldA addiMinusOneMem 0#32 = 1#8 := by native_decide
example : fieldB addiMinusOneMem 0#32 = 0#8 := by native_decide
example : fieldC addiMinusOneMem 0#32 = 0xff#8 := by native_decide
example : byteToRegIndex? (fieldA addiMinusOneMem 0#32) = some 1#3 := by native_decide
example : byteToRegIndex? (fieldB addiMinusOneMem 0#32) = some x0 := by native_decide
example : sext8to32 (fieldC addiMinusOneMem 0#32) = 0xffffffff#32 := by native_decide

def addiFortyOneConfig : Config Status Γ :=
  configAt .running 0#32 zeroRegs addiFortyOneMem

def afterAddiFortyOne : Config Status Γ :=
  addiTransition.nextConfig addiFortyOneConfig

example : Eval.evalBool addiFortyOneConfig.env addiGuard = true := by native_decide
example : afterAddiFortyOne.control = .running := rfl
example : Env.lookup afterAddiFortyOne.env pcVar = 4#32 := by native_decide
example : readReg (Env.lookup afterAddiFortyOne.env regsVar) 1#3 = 41#32 := by native_decide
example : Env.lookup afterAddiFortyOne.env memVar 0#32 = addiOpcode := by native_decide

def afterAddiX0Destination : Config Status Γ :=
  addiTransition.nextConfig (configAt .running 0#32 zeroRegs addiX0DestinationMem)

example : readReg (Env.lookup afterAddiX0Destination.env regsVar) x0 = 0#32 := by native_decide
example : readReg (Env.lookup afterAddiX0Destination.env regsVar) 1#3 = 0#32 := by native_decide

def regsX1One : Regs :=
  writeReg zeroRegs 1#3 1#32

def afterAddiDecrement : Config Status Γ :=
  addiTransition.nextConfig (configAt .running 0#32 regsX1One addiDecrementMem)

example : readReg (Env.lookup afterAddiDecrement.env regsVar) 1#3 = 0#32 := by native_decide

def afterAddiInvalidRegister : Config Status Γ :=
  addiInvalidRegisterTransition.nextConfig (configAt .running 0#32 zeroRegs addiInvalidRegisterMem)

example : Eval.evalBool (configAt .running 0#32 zeroRegs addiInvalidRegisterMem).env
    addiInvalidRegisterGuard = true := by native_decide
example : afterAddiInvalidRegister.control = .stuck .invalidRegister := rfl

def regsForAddSimple : Regs :=
  writeReg (writeReg zeroRegs 1#3 10#32) 2#3 32#32

def afterAddSimple : Config Status Γ :=
  addTransition.nextConfig (configAt .running 0#32 regsForAddSimple addSimpleMem)

example : Eval.evalBool (configAt .running 0#32 regsForAddSimple addSimpleMem).env
    addGuard = true := by native_decide
example : afterAddSimple.control = .running := rfl
example : Env.lookup afterAddSimple.env pcVar = 4#32 := by native_decide
example : readReg (Env.lookup afterAddSimple.env regsVar) 3#3 = 42#32 := by native_decide
example : Env.lookup afterAddSimple.env memVar 0#32 = addOpcode := by native_decide

def afterAddX0Destination : Config Status Γ :=
  addTransition.nextConfig (configAt .running 0#32 regsForAddSimple addX0DestinationMem)

example : readReg (Env.lookup afterAddX0Destination.env regsVar) x0 = 0#32 := by native_decide
example : readReg (Env.lookup afterAddX0Destination.env regsVar) 1#3 = 10#32 := by native_decide

def regsForAddWraparound : Regs :=
  writeReg (writeReg zeroRegs 1#3 0xffffffff#32) 2#3 1#32

def afterAddWraparound : Config Status Γ :=
  addTransition.nextConfig (configAt .running 0#32 regsForAddWraparound addWraparoundMem)

example : readReg (Env.lookup afterAddWraparound.env regsVar) 1#3 = 0#32 := by native_decide

def afterAddInvalidRegister : Config Status Γ :=
  addInvalidRegisterTransition.nextConfig (configAt .running 0#32 zeroRegs addInvalidRegisterMem)

example : Eval.evalBool (configAt .running 0#32 zeroRegs addInvalidRegisterMem).env
    addInvalidRegisterGuard = true := by native_decide
example : afterAddInvalidRegister.control = .stuck .invalidRegister := rfl

def regsForLbBase20 : Regs :=
  writeReg zeroRegs 2#3 20#32

def afterLbByteFF : Config Status Γ :=
  lbTransition.nextConfig (configAt .running 0#32 regsForLbBase20 lbByteFFMem)

example : Eval.evalBool (configAt .running 0#32 regsForLbBase20 lbByteFFMem).env
    lbGuard = true := by native_decide
example : afterLbByteFF.control = .running := rfl
example : Env.lookup afterLbByteFF.env pcVar = 4#32 := by native_decide
example : readReg (Env.lookup afterLbByteFF.env regsVar) 1#3 = 0x000000ff#32 := by native_decide
example : Env.lookup afterLbByteFF.env memVar 20#32 = 0xff#8 := by native_decide

def afterLbPositiveOffset : Config Status Γ :=
  lbTransition.nextConfig (configAt .running 0#32 regsForLbBase20 lbPositiveOffsetMem)

example : readReg (Env.lookup afterLbPositiveOffset.env regsVar) 1#3 = 0x2a#32 := by native_decide

def afterLbNegativeOffset : Config Status Γ :=
  lbTransition.nextConfig (configAt .running 0#32 regsForLbBase20 lbNegativeOffsetMem)

example : readReg (Env.lookup afterLbNegativeOffset.env regsVar) 1#3 = 0x33#32 := by native_decide

def regsForLbWraparound : Regs :=
  writeReg zeroRegs 2#3 0xffffffff#32

def afterLbWraparoundAddr : Config Status Γ :=
  lbTransition.nextConfig (configAt .running 0#32 regsForLbWraparound lbWraparoundAddrMem)

example : readReg (Env.lookup afterLbWraparoundAddr.env regsVar) 1#3 = 0x44#32 := by native_decide

def afterLbX0Destination : Config Status Γ :=
  lbTransition.nextConfig (configAt .running 0#32 regsForLbBase20 lbX0DestinationMem)

example : readReg (Env.lookup afterLbX0Destination.env regsVar) x0 = 0#32 := by native_decide
example : readReg (Env.lookup afterLbX0Destination.env regsVar) 1#3 = 0#32 := by native_decide

def afterLbInvalidRegister : Config Status Γ :=
  lbInvalidRegisterTransition.nextConfig (configAt .running 0#32 zeroRegs lbInvalidRegisterMem)

example : Eval.evalBool (configAt .running 0#32 zeroRegs lbInvalidRegisterMem).env
    lbInvalidRegisterGuard = true := by native_decide
example : afterLbInvalidRegister.control = .stuck .invalidRegister := rfl

def regsForSbLow8 : Regs :=
  writeReg (writeReg zeroRegs 1#3 0x123456ab#32) 2#3 20#32

def afterSbLow8Store : Config Status Γ :=
  sbTransition.nextConfig (configAt .running 0#32 regsForSbLow8 sbLow8StoreMem)

example : Eval.evalBool (configAt .running 0#32 regsForSbLow8 sbLow8StoreMem).env
    sbGuard = true := by native_decide
example : afterSbLow8Store.control = .running := rfl
example : Env.lookup afterSbLow8Store.env pcVar = 4#32 := by native_decide
example : readReg (Env.lookup afterSbLow8Store.env regsVar) 1#3 = 0x123456ab#32 := by native_decide
example : Env.lookup afterSbLow8Store.env memVar 20#32 = 0xab#8 := by native_decide

def afterSbNegativeOffset : Config Status Γ :=
  sbTransition.nextConfig (configAt .running 0#32 regsForSbLow8 sbNegativeOffsetMem)

example : Env.lookup afterSbNegativeOffset.env memVar 19#32 = 0xab#8 := by native_decide

def regsForSbWraparound : Regs :=
  writeReg (writeReg zeroRegs 1#3 0x123456ab#32) 2#3 0xffffffff#32

def afterSbWraparoundAddr : Config Status Γ :=
  sbTransition.nextConfig (configAt .running 0#32 regsForSbWraparound sbWraparoundAddrMem)

example : Env.lookup afterSbWraparoundAddr.env memVar 0#32 = 0xab#8 := by native_decide

def afterSbInvalidRegister : Config Status Γ :=
  sbInvalidRegisterTransition.nextConfig (configAt .running 0#32 zeroRegs sbInvalidRegisterMem)

example : Eval.evalBool (configAt .running 0#32 zeroRegs sbInvalidRegisterMem).env
    sbInvalidRegisterGuard = true := by native_decide
example : afterSbInvalidRegister.control = .stuck .invalidRegister := rfl

def regsBeqEqual : Regs :=
  writeReg (writeReg zeroRegs 1#3 7#32) 2#3 7#32

def regsBeqUnequal : Regs :=
  writeReg (writeReg zeroRegs 1#3 7#32) 2#3 8#32

def afterBeqTaken : Config Status Γ :=
  beqTakenTransition.nextConfig (configAt .running 0#32 regsBeqEqual beqTakenMem)

example : Eval.evalBool (configAt .running 0#32 regsBeqEqual beqTakenMem).env
    beqTakenGuard = true := by native_decide
example : afterBeqTaken.control = .running := rfl
example : Env.lookup afterBeqTaken.env pcVar = 8#32 := by native_decide
example : Env.lookup afterBeqTaken.env regsVar = regsBeqEqual := rfl
example : Env.lookup afterBeqTaken.env memVar = beqTakenMem := rfl

def afterBeqNotTaken : Config Status Γ :=
  beqNotTakenTransition.nextConfig (configAt .running 0#32 regsBeqUnequal beqMisalignedTargetMem)

example : Eval.evalBool (configAt .running 0#32 regsBeqUnequal beqMisalignedTargetMem).env
    beqNotTakenGuard = true := by native_decide
example : afterBeqNotTaken.control = .running := rfl
example : Env.lookup afterBeqNotTaken.env pcVar = 4#32 := by native_decide

def afterBeqMisalignedTarget : Config Status Γ :=
  beqMisalignedTargetTransition.nextConfig (configAt .running 0#32 regsBeqEqual beqMisalignedTargetMem)

example : Eval.evalBool (configAt .running 0#32 regsBeqEqual beqMisalignedTargetMem).env
    beqMisalignedTargetGuard = true := by native_decide
example : afterBeqMisalignedTarget.control = .stuck .misalignedTarget := rfl

def afterBeqNegativeOffset : Config Status Γ :=
  beqTakenTransition.nextConfig (configAt .running 4#32 regsBeqEqual beqNegativeOffsetMem)

example : Eval.evalBool (configAt .running 4#32 regsBeqEqual beqNegativeOffsetMem).env
    beqTakenGuard = true := by native_decide
example : Env.lookup afterBeqNegativeOffset.env pcVar = 0#32 := by native_decide

def afterBeqInvalidRegister : Config Status Γ :=
  beqInvalidRegisterTransition.nextConfig (configAt .running 0#32 zeroRegs beqInvalidRegisterMem)

example : Eval.evalBool (configAt .running 0#32 zeroRegs beqInvalidRegisterMem).env
    beqInvalidRegisterGuard = true := by native_decide
example : afterBeqInvalidRegister.control = .stuck .invalidRegister := rfl

def afterGotoForward : Config Status Γ :=
  gotoAlignedTransition.nextConfig (configAt .running 0#32 zeroRegs gotoForwardMem)

example : gotoTarget gotoForwardMem 0#32 = 572#32 := by native_decide
example : Eval.evalBool (configAt .running 0#32 zeroRegs gotoForwardMem).env
    gotoAlignedGuard = true := by native_decide
example : afterGotoForward.control = .running := rfl
example : Env.lookup afterGotoForward.env pcVar = 572#32 := by native_decide
example : Env.lookup afterGotoForward.env regsVar = zeroRegs := rfl
example : Env.lookup afterGotoForward.env memVar = gotoForwardMem := rfl

def afterGotoNegative : Config Status Γ :=
  gotoAlignedTransition.nextConfig (configAt .running 4#32 zeroRegs gotoNegativeMem)

example : gotoTarget gotoNegativeMem 4#32 = 0#32 := by native_decide
example : Eval.evalBool (configAt .running 4#32 zeroRegs gotoNegativeMem).env
    gotoAlignedGuard = true := by native_decide
example : Env.lookup afterGotoNegative.env pcVar = 0#32 := by native_decide

def afterGotoMisalignedTarget : Config Status Γ :=
  gotoMisalignedTargetTransition.nextConfig (configAt .running 0#32 zeroRegs gotoMisalignedTargetMem)

example : gotoTarget gotoMisalignedTargetMem 0#32 = 2#32 := by native_decide
example : Eval.evalBool (configAt .running 0#32 zeroRegs gotoMisalignedTargetMem).env
    gotoMisalignedTargetGuard = true := by native_decide
example : afterGotoMisalignedTarget.control = .stuck .misalignedTarget := rfl
example : Env.lookup afterGotoMisalignedTarget.env pcVar = 0#32 := by native_decide

def regsSlliInput : Regs :=
  Eval.memStore zeroRegs 1#3 1#32

def afterSlliByEight : Config Status Γ :=
  slliTransition.nextConfig (configAt .running 0#32 regsSlliInput slliByEightMem)

example : Eval.evalBool (configAt .running 0#32 regsSlliInput slliByEightMem).env
    slliGuard = true := by native_decide
example : afterSlliByEight.control = .running := rfl
example : Env.lookup afterSlliByEight.env pcVar = 4#32 := by native_decide
example : Env.lookup afterSlliByEight.env regsVar 2#3 = 0x00000100#32 := by native_decide

def afterSlliMaskedZero : Config Status Γ :=
  slliTransition.nextConfig (configAt .running 0#32 regsSlliInput slliMaskedZeroMem)

example : Env.lookup afterSlliMaskedZero.env regsVar 2#3 = 1#32 := by native_decide

def afterSlliMaskedThirtyOne : Config Status Γ :=
  slliTransition.nextConfig (configAt .running 0#32 regsSlliInput slliMaskedThirtyOneMem)

example : Env.lookup afterSlliMaskedThirtyOne.env regsVar 2#3 = 0x80000000#32 := by native_decide

def afterSlliX0Destination : Config Status Γ :=
  slliTransition.nextConfig (configAt .running 0#32 regsSlliInput slliX0DestinationMem)

example : Env.lookup afterSlliX0Destination.env regsVar 1#3 = 1#32 := by native_decide

def afterSlliX0Source : Config Status Γ :=
  slliTransition.nextConfig (configAt .running 0#32 regsSlliInput slliX0SourceMem)

example : Env.lookup afterSlliX0Source.env regsVar 2#3 = 0#32 := by native_decide

def afterSlliInvalidRegister : Config Status Γ :=
  slliInvalidRegisterTransition.nextConfig (configAt .running 0#32 regsSlliInput slliInvalidRegisterMem)

example : Eval.evalBool (configAt .running 0#32 regsSlliInput slliInvalidRegisterMem).env
    slliInvalidRegisterGuard = true := by native_decide
example : afterSlliInvalidRegister.control = .stuck .invalidRegister := rfl

def regsSrliInput : Regs :=
  Eval.memStore zeroRegs 1#3 0x80000000#32

def afterSrliByEight : Config Status Γ :=
  srliTransition.nextConfig (configAt .running 0#32 regsSrliInput srliByEightMem)

example : Eval.evalBool (configAt .running 0#32 regsSrliInput srliByEightMem).env
    srliGuard = true := by native_decide
example : afterSrliByEight.control = .running := rfl
example : Env.lookup afterSrliByEight.env pcVar = 4#32 := by native_decide
example : Env.lookup afterSrliByEight.env regsVar 2#3 = 0x00800000#32 := by native_decide

def afterSrliMaskedZero : Config Status Γ :=
  srliTransition.nextConfig (configAt .running 0#32 regsSrliInput srliMaskedZeroMem)

example : Env.lookup afterSrliMaskedZero.env regsVar 2#3 = 0x80000000#32 := by native_decide

def afterSrliMaskedThirtyOne : Config Status Γ :=
  srliTransition.nextConfig (configAt .running 0#32 regsSrliInput srliMaskedThirtyOneMem)

example : Env.lookup afterSrliMaskedThirtyOne.env regsVar 2#3 = 1#32 := by native_decide

def afterSrliX0Destination : Config Status Γ :=
  srliTransition.nextConfig (configAt .running 0#32 regsSrliInput srliX0DestinationMem)

example : Env.lookup afterSrliX0Destination.env regsVar 1#3 = 0x80000000#32 := by native_decide

def afterSrliX0Source : Config Status Γ :=
  srliTransition.nextConfig (configAt .running 0#32 regsSrliInput srliX0SourceMem)

example : Env.lookup afterSrliX0Source.env regsVar 2#3 = 0#32 := by native_decide

def afterSrliInvalidRegister : Config Status Γ :=
  srliInvalidRegisterTransition.nextConfig (configAt .running 0#32 regsSrliInput srliInvalidRegisterMem)

example : Eval.evalBool (configAt .running 0#32 regsSrliInput srliInvalidRegisterMem).env
    srliInvalidRegisterGuard = true := by native_decide
example : afterSrliInvalidRegister.control = .stuck .invalidRegister := rfl

def regsSraiInput : Regs :=
  Eval.memStore zeroRegs 1#3 0x80000000#32

def regsSraiPositiveInput : Regs :=
  Eval.memStore zeroRegs 1#3 0x7fffffff#32

def afterSraiByEight : Config Status Γ :=
  sraiTransition.nextConfig (configAt .running 0#32 regsSraiInput sraiByEightMem)

example : Eval.evalBool (configAt .running 0#32 regsSraiInput sraiByEightMem).env
    sraiGuard = true := by native_decide
example : afterSraiByEight.control = .running := rfl
example : Env.lookup afterSraiByEight.env pcVar = 4#32 := by native_decide
example : Env.lookup afterSraiByEight.env regsVar 2#3 = 0xff800000#32 := by native_decide

def afterSraiMaskedZero : Config Status Γ :=
  sraiTransition.nextConfig (configAt .running 0#32 regsSraiInput sraiMaskedZeroMem)

example : Env.lookup afterSraiMaskedZero.env regsVar 2#3 = 0x80000000#32 := by native_decide

def afterSraiMaskedThirtyOne : Config Status Γ :=
  sraiTransition.nextConfig (configAt .running 0#32 regsSraiInput sraiMaskedThirtyOneMem)

example : Env.lookup afterSraiMaskedThirtyOne.env regsVar 2#3 = 0xffffffff#32 := by native_decide

def afterSraiPositiveMaskedThirtyOne : Config Status Γ :=
  sraiTransition.nextConfig (configAt .running 0#32 regsSraiPositiveInput sraiPositiveMaskedThirtyOneMem)

example : Env.lookup afterSraiPositiveMaskedThirtyOne.env regsVar 2#3 = 0#32 := by native_decide

def afterSraiX0Destination : Config Status Γ :=
  sraiTransition.nextConfig (configAt .running 0#32 regsSraiInput sraiX0DestinationMem)

example : Env.lookup afterSraiX0Destination.env regsVar 1#3 = 0x80000000#32 := by native_decide

def afterSraiX0Source : Config Status Γ :=
  sraiTransition.nextConfig (configAt .running 0#32 regsSraiInput sraiX0SourceMem)

example : Env.lookup afterSraiX0Source.env regsVar 2#3 = 0#32 := by native_decide

def afterSraiInvalidRegister : Config Status Γ :=
  sraiInvalidRegisterTransition.nextConfig (configAt .running 0#32 regsSraiInput sraiInvalidRegisterMem)

example : Eval.evalBool (configAt .running 0#32 regsSraiInput sraiInvalidRegisterMem).env
    sraiInvalidRegisterGuard = true := by native_decide
example : afterSraiInvalidRegister.control = .stuck .invalidRegister := rfl

example : opByte rawHaltWithTrailingBytesMem 0#32 = haltOpcode := by native_decide
example : validOpcodeByte (opByte rawHaltWithTrailingBytesMem 0#32) = true := by native_decide
example : fieldA rawHaltWithTrailingBytesMem 0#32 = 0xaa#8 := by native_decide
example : fieldB rawHaltWithTrailingBytesMem 0#32 = 0xbb#8 := by native_decide
example : fieldC rawHaltWithTrailingBytesMem 0#32 = 0xcc#8 := by native_decide

def haltRuntimeConfig : Config Status Γ :=
  configAt .running 0#32 zeroRegs rawHaltWithTrailingBytesMem

def afterHaltRuntime : Config Status Γ :=
  haltTransition.nextConfig haltRuntimeConfig

example : Eval.evalBool haltRuntimeConfig.env haltGuard = true := by native_decide
example : afterHaltRuntime.control = .halted := rfl
example : Env.lookup afterHaltRuntime.env pcVar = 0#32 := by native_decide
example : Env.lookup afterHaltRuntime.env regsVar 1#3 = 0#32 := by native_decide
example : Env.lookup afterHaltRuntime.env memVar 1#32 = 0xaa#8 := by native_decide

def invalidOpcodeRuntimeConfig : Config Status Γ :=
  configAt .running 0#32 zeroRegs invalidOpcodeMem

def afterInvalidOpcode : Config Status Γ :=
  invalidOpcodeTransition.nextConfig invalidOpcodeRuntimeConfig

example : Eval.evalBool invalidOpcodeRuntimeConfig.env invalidOpcodeGuard = true := by native_decide
example : afterInvalidOpcode.control = .stuck .invalidOpcode := rfl

def misalignedRuntimeConfig : Config Status Γ :=
  configAt .running 1#32 zeroRegs rawHaltWithTrailingBytesMem

def afterMisalignedPc : Config Status Γ :=
  misalignedPcTransition.nextConfig misalignedRuntimeConfig

example : Eval.evalBool misalignedRuntimeConfig.env misalignedPcGuard = true := by native_decide
example : afterMisalignedPc.control = .stuck .misalignedPc := rfl

example : C.transAt .halted = [] := rfl
example : C.transAt (.stuck .invalidOpcode) = [] := rfl

example : enabledTransitions (configAt .halted 0#32 zeroRegs zeroMem) = [] := rfl
example : enabledTransitions (configAt (.stuck .invalidOpcode) 0#32 zeroRegs zeroMem) = [] := rfl

example : (enabledTransitions haltRuntimeConfig).length = 1 := by native_decide
example : (enabledTransitions invalidOpcodeRuntimeConfig).length = 1 := by native_decide
example : (enabledTransitions misalignedRuntimeConfig).length = 1 := by native_decide
example : (enabledTransitions (configAt .running 0#32 zeroRegs addiFortyOneMem)).length = 1 := by
  native_decide
example : (enabledTransitions (configAt .running 0#32 regsForAddSimple addSimpleMem)).length = 1 := by
  native_decide
example : (enabledTransitions (configAt .running 0#32 regsForLbBase20 lbByteFFMem)).length = 1 := by
  native_decide
example : (enabledTransitions (configAt .running 0#32 regsForSbLow8 sbLow8StoreMem)).length = 1 := by
  native_decide
example : (enabledTransitions (configAt .running 0#32 regsBeqEqual beqTakenMem)).length = 1 := by
  native_decide

example : Eval.evalBool misalignedRuntimeConfig.env invalidOpcodeGuard = false := by native_decide
example : Eval.evalBool invalidOpcodeRuntimeConfig.env haltGuard = false := by native_decide
example : Eval.evalBool (configAt .running 0#32 zeroRegs addiInvalidRegisterMem).env
    addiGuard = false := by native_decide
example : Eval.evalBool (configAt .running 0#32 zeroRegs beqInvalidRegisterMem).env
    beqTakenGuard = false := by native_decide
example : Eval.evalBool (configAt .running 0#32 zeroRegs beqInvalidRegisterMem).env
    beqNotTakenGuard = false := by native_decide
example : Eval.evalBool (configAt .running 0#32 zeroRegs beqInvalidRegisterMem).env
    beqMisalignedTargetGuard = false := by native_decide
example : Eval.evalBool (configAt .running 0#32 regsBeqUnequal beqMisalignedTargetMem).env
    beqMisalignedTargetGuard = false := by native_decide

example : Eval.evalBv (env 0#32 zeroRegs addiMinusOneMem) opByteExpr = addiOpcode := by
  native_decide
example : Eval.evalBv (env 0#32 zeroRegs addiMinusOneMem) fieldCExpr = 0xff#8 := by
  native_decide
example : Eval.evalBv (env 0#32 zeroRegs addiMinusOneMem)
    (sext8to32Expr fieldCExpr) = 0xffffffff#32 := by
  native_decide

theorem opByte_layout (mem : Mem) (pc : Addr) :
    opByte mem pc = mem (pcFieldAddr pc 0) := rfl

theorem fieldA_layout (mem : Mem) (pc : Addr) :
    fieldA mem pc = mem (pcFieldAddr pc 1) := rfl

theorem fieldB_layout (mem : Mem) (pc : Addr) :
    fieldB mem pc = mem (pcFieldAddr pc 2) := rfl

theorem fieldC_layout (mem : Mem) (pc : Addr) :
    fieldC mem pc = mem (pcFieldAddr pc 3) := rfl

end Programmable
end TinyMemory
end Examples

end QfAbv
end LTS
end Ghot
