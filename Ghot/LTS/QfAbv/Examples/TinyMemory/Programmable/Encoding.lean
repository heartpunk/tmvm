import Std.Tactic.BVDecide
import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable

/-!
Encoding helpers for programmable TinyMemory.

This module is an assembler/byte-emission layer over the authoritative
programmable STS in `Programmable.lean`. It does not define instruction
semantics. Runtime execution remains the raw-memory STS `Programmable.C`.
-/

namespace Ghot
namespace LTS
namespace QfAbv

namespace Examples
namespace TinyMemory
namespace Programmable
namespace Encoding

/-- Four raw instruction bytes in TinyMemory's fixed `[op,a,b,c]` layout. -/
structure InstrBytes where
  op : Byte
  a : Byte
  b : Byte
  c : Byte
  deriving DecidableEq, Repr

/-- Convert an instruction record to byte emission order. -/
def InstrBytes.toList (bytes : InstrBytes) : List Byte :=
  [bytes.op, bytes.a, bytes.b, bytes.c]

/-- Primitive instruction representation for assembly/encoding only.

This datatype is not a runtime semantic authority. The runtime STS executes raw
memory bytes via `Programmable.C`; `PrimitiveInstruction` only helps emit and
check those bytes. -/
inductive PrimitiveInstruction where
  | halt
  | addi (rd rs1 : RegIndex) (imm8 : Byte)
  | add (rd rs1 rs2 : RegIndex)
  | lb (rd rs1 : RegIndex) (off8 : Byte)
  | sb (rs2 rs1 : RegIndex) (off8 : Byte)
  | beq (rs1 rs2 : RegIndex) (off8 : Byte)
  | goto (off24 : BitVec 24)
  | slli (rd rs1 : RegIndex) (shamt8 : Byte)
  | srli (rd rs1 : RegIndex) (shamt8 : Byte)
  | srai (rd rs1 : RegIndex) (shamt8 : Byte)
  | mul (rd rs1 rs2 : RegIndex)
  deriving DecidableEq, Repr

/-- Decode errors for the assembler/encoding helper. These are not architectural
`StuckReason`s; raw runtime execution reaches `stuck` only through the STS. -/
inductive DecodeError where
  | invalidOpcode (op : Byte)
  | invalidRegister (field : String) (value : Byte)
  deriving DecidableEq, Repr

/-- Widen a register-array key back into the raw instruction-byte field. -/
def regIndexByte (idx : RegIndex) : Byte :=
  BitVec.zeroExtend byteWidth idx

/-- Low byte of a 24-bit GOTO displacement payload. -/
def off24Lo (off24 : BitVec 24) : Byte :=
  BitVec.extractLsb 7 0 off24

/-- Middle byte of a 24-bit GOTO displacement payload. -/
def off24Mid (off24 : BitVec 24) : Byte :=
  BitVec.extractLsb 15 8 off24

/-- High byte of a 24-bit GOTO displacement payload. -/
def off24Hi (off24 : BitVec 24) : Byte :=
  BitVec.extractLsb 23 16 off24

/-- Reassembling the three emitted GOTO bytes recovers the original 24-bit payload. -/
theorem pack24_off24_bytes (off24 : BitVec 24) :
    pack24 (off24Lo off24) (off24Mid off24) (off24Hi off24) = off24 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [pack24, off24Lo, off24Mid, off24Hi]
  rw [BitVec.getElem_append hi]
  by_cases h16 : i < 16
  · simp [h16]
    rw [BitVec.getElem_append h16]
    by_cases h8 : i < 8
    · simp [h8]
      rfl
    · simp [h8]
      have heq : 8 + (i - 8) = i := by omega
      rw [heq]
      rfl
  · simp [h16]
    have heq : 16 + (i - 16) = i := by omega
    rw [heq]
    rfl

/-- Primitive byte encoding. HALT is emitted canonically as `[0,0,0,0]`; runtime
HALT still ignores trailing bytes in raw memory. -/
def encodePrimitive : PrimitiveInstruction → InstrBytes
  | .halt =>
      { op := haltOpcode, a := 0#8, b := 0#8, c := 0#8 }
  | .addi rd rs1 imm8 =>
      { op := addiOpcode, a := regIndexByte rd, b := regIndexByte rs1, c := imm8 }
  | .add rd rs1 rs2 =>
      { op := addOpcode, a := regIndexByte rd, b := regIndexByte rs1, c := regIndexByte rs2 }
  | .lb rd rs1 off8 =>
      { op := lbOpcode, a := regIndexByte rd, b := regIndexByte rs1, c := off8 }
  | .sb rs2 rs1 off8 =>
      { op := sbOpcode, a := regIndexByte rs2, b := regIndexByte rs1, c := off8 }
  | .beq rs1 rs2 off8 =>
      { op := beqOpcode, a := regIndexByte rs1, b := regIndexByte rs2, c := off8 }
  | .goto off24 =>
      { op := gotoOpcode, a := off24Lo off24, b := off24Mid off24, c := off24Hi off24 }
  | .slli rd rs1 shamt8 =>
      { op := slliOpcode, a := regIndexByte rd, b := regIndexByte rs1, c := shamt8 }
  | .srli rd rs1 shamt8 =>
      { op := srliOpcode, a := regIndexByte rd, b := regIndexByte rs1, c := shamt8 }
  | .srai rd rs1 shamt8 =>
      { op := sraiOpcode, a := regIndexByte rd, b := regIndexByte rs1, c := shamt8 }
  | .mul rd rs1 rs2 =>
      { op := mulOpcode, a := regIndexByte rd, b := regIndexByte rs1, c := regIndexByte rs2 }

/-- Decode a raw register byte for assembler/encoding sanity checks. -/
def decodeReg (field : String) (b : Byte) : Except DecodeError RegIndex :=
  if validRegisterByte b then
    .ok (regIndexFromByte b)
  else
    .error (.invalidRegister field b)

/-- Decode helper for assembled primitive instruction bytes.

This is not authoritative runtime decode. It is a byte-level sanity helper for
assembler checks. In particular, raw HALT trailing bytes are canonicalized to
`.halt`, while `encodePrimitive .halt` emits zero trailing bytes. -/
def decodePrimitive? (bytes : InstrBytes) : Except DecodeError PrimitiveInstruction :=
  if bytes.op = haltOpcode then
    .ok .halt
  else if bytes.op = addiOpcode then do
    let rd ← decodeReg "rd" bytes.a
    let rs1 ← decodeReg "rs1" bytes.b
    .ok (.addi rd rs1 bytes.c)
  else if bytes.op = addOpcode then do
    let rd ← decodeReg "rd" bytes.a
    let rs1 ← decodeReg "rs1" bytes.b
    let rs2 ← decodeReg "rs2" bytes.c
    .ok (.add rd rs1 rs2)
  else if bytes.op = lbOpcode then do
    let rd ← decodeReg "rd" bytes.a
    let rs1 ← decodeReg "rs1" bytes.b
    .ok (.lb rd rs1 bytes.c)
  else if bytes.op = sbOpcode then do
    let rs2 ← decodeReg "rs2" bytes.a
    let rs1 ← decodeReg "rs1" bytes.b
    .ok (.sb rs2 rs1 bytes.c)
  else if bytes.op = beqOpcode then do
    let rs1 ← decodeReg "rs1" bytes.a
    let rs2 ← decodeReg "rs2" bytes.b
    .ok (.beq rs1 rs2 bytes.c)
  else if bytes.op = gotoOpcode then
    .ok (.goto (pack24 bytes.a bytes.b bytes.c))
  else if bytes.op = slliOpcode then do
    let rd ← decodeReg "rd" bytes.a
    let rs1 ← decodeReg "rs1" bytes.b
    .ok (.slli rd rs1 bytes.c)
  else if bytes.op = srliOpcode then do
    let rd ← decodeReg "rd" bytes.a
    let rs1 ← decodeReg "rs1" bytes.b
    .ok (.srli rd rs1 bytes.c)
  else if bytes.op = sraiOpcode then do
    let rd ← decodeReg "rd" bytes.a
    let rs1 ← decodeReg "rs1" bytes.b
    .ok (.srai rd rs1 bytes.c)
  else if bytes.op = mulOpcode then do
    let rd ← decodeReg "rd" bytes.a
    let rs1 ← decodeReg "rs1" bytes.b
    let rs2 ← decodeReg "rs2" bytes.c
    .ok (.mul rd rs1 rs2)
  else
    .error (.invalidOpcode bytes.op)

/-- Widened register indices always produce valid raw register fields. -/
theorem validRegisterByte_regIndexByte (idx : RegIndex) :
    validRegisterByte (regIndexByte idx) = true := by
  unfold validRegisterByte regIndexByte byteWidth numRegs
  bv_decide

/-- Widening a register index and narrowing it back recovers the same key. -/
theorem regIndexFromByte_regIndexByte (idx : RegIndex) :
    regIndexFromByte (regIndexByte idx) = idx := by
  unfold regIndexFromByte regIndexByte byteWidth
  bv_decide

/-- Encoding then decoding an assembled primitive instruction is identity.
HALT canonicalization is on the raw decode side, so it does not disturb this
encode/decode direction. -/
theorem decode_encode_primitive (p : PrimitiveInstruction) :
    decodePrimitive? (encodePrimitive p) = .ok p := by
  cases p <;>
    simp [decodePrimitive?, encodePrimitive, decodeReg,
      validRegisterByte_regIndexByte, regIndexFromByte_regIndexByte,
      haltOpcode, addiOpcode, addOpcode, lbOpcode, sbOpcode, beqOpcode, gotoOpcode,
      slliOpcode, srliOpcode, sraiOpcode, mulOpcode, pack24_off24_bytes] <;>
    rfl

/-- Encoded primitive register fields are valid wherever the primitive layout
uses register fields. -/
theorem encodePrimitive_register_fields_valid (p : PrimitiveInstruction) :
    let bytes := encodePrimitive p
    match p with
    | .halt => bytes.a = 0#8 ∧ bytes.b = 0#8 ∧ bytes.c = 0#8
    | .addi _ _ _ => validRegisterByte bytes.a = true ∧ validRegisterByte bytes.b = true
    | .add _ _ _ =>
        validRegisterByte bytes.a = true ∧ validRegisterByte bytes.b = true ∧
          validRegisterByte bytes.c = true
    | .lb _ _ _ => validRegisterByte bytes.a = true ∧ validRegisterByte bytes.b = true
    | .sb _ _ _ => validRegisterByte bytes.a = true ∧ validRegisterByte bytes.b = true
    | .beq _ _ _ => validRegisterByte bytes.a = true ∧ validRegisterByte bytes.b = true
    | .goto _ => true
    | .slli _ _ _ => validRegisterByte bytes.a = true ∧ validRegisterByte bytes.b = true
    | .srli _ _ _ => validRegisterByte bytes.a = true ∧ validRegisterByte bytes.b = true
    | .srai _ _ _ => validRegisterByte bytes.a = true ∧ validRegisterByte bytes.b = true
    | .mul _ _ _ =>
        validRegisterByte bytes.a = true ∧ validRegisterByte bytes.b = true ∧
          validRegisterByte bytes.c = true := by
  cases p <;> simp [encodePrimitive, validRegisterByte_regIndexByte]

example : (encodePrimitive .halt).toList = [0#8, 0#8, 0#8, 0#8] := rfl

example : (encodePrimitive (.addi 1#3 0#3 0xff#8)).toList =
    [addiOpcode, 1#8, 0#8, 0xff#8] := rfl

example : (encodePrimitive (.add 3#3 1#3 2#3)).toList =
    [addOpcode, 3#8, 1#8, 2#8] := rfl

example : (encodePrimitive (.lb 2#3 1#3 0x80#8)).toList =
    [lbOpcode, 2#8, 1#8, 0x80#8] := rfl

example : (encodePrimitive (.sb 2#3 1#3 0xff#8)).toList =
    [sbOpcode, 2#8, 1#8, 0xff#8] := rfl

example : (encodePrimitive (.beq 1#3 2#3 0xfc#8)).toList =
    [beqOpcode, 1#8, 2#8, 0xfc#8] := rfl

example : (encodePrimitive (.goto 0x00023c#24)).toList =
    [gotoOpcode, 0x3c#8, 0x02#8, 0x00#8] := by
  native_decide

example : (encodePrimitive (.goto 0xfffffc#24)).toList =
    [gotoOpcode, 0xfc#8, 0xff#8, 0xff#8] := by
  native_decide

example : (encodePrimitive (.slli 2#3 1#3 8#8)).toList =
    [slliOpcode, 2#8, 1#8, 8#8] := rfl

example : (encodePrimitive (.slli 2#3 1#3 0xff#8)).toList =
    [slliOpcode, 2#8, 1#8, 0xff#8] := rfl

example : (encodePrimitive (.srli 2#3 1#3 8#8)).toList =
    [srliOpcode, 2#8, 1#8, 8#8] := rfl

example : (encodePrimitive (.srli 2#3 1#3 0xff#8)).toList =
    [srliOpcode, 2#8, 1#8, 0xff#8] := rfl

example : (encodePrimitive (.srai 2#3 1#3 8#8)).toList =
    [sraiOpcode, 2#8, 1#8, 8#8] := rfl

example : (encodePrimitive (.srai 2#3 1#3 0xff#8)).toList =
    [sraiOpcode, 2#8, 1#8, 0xff#8] := rfl

example : (encodePrimitive (.mul 3#3 1#3 2#3)).toList =
    [mulOpcode, 3#8, 1#8, 2#8] := rfl

example : decodePrimitive? { op := haltOpcode, a := 0xaa#8, b := 0xbb#8, c := 0xcc#8 } =
    .ok .halt := by
  simp [decodePrimitive?, haltOpcode]

example : decodePrimitive? { op := 0xff#8, a := 0#8, b := 0#8, c := 0#8 } =
    .error (.invalidOpcode 0xff#8) := by
  simp [decodePrimitive?, haltOpcode, addiOpcode, addOpcode, lbOpcode, sbOpcode, beqOpcode,
    gotoOpcode, slliOpcode, srliOpcode, sraiOpcode, mulOpcode]

example : decodePrimitive? { op := gotoOpcode, a := 0xfc#8, b := 0xff#8, c := 0xff#8 } =
    .ok (.goto 0xfffffc#24) := by
  simp [decodePrimitive?, pack24, haltOpcode, addiOpcode, addOpcode, lbOpcode, sbOpcode,
    beqOpcode, gotoOpcode]

example : decodePrimitive? { op := slliOpcode, a := 2#8, b := 1#8, c := 0x20#8 } =
    .ok (.slli 2#3 1#3 0x20#8) := by
  have hRd : validRegisterByte 2#8 = true := by native_decide
  have hRs1 : validRegisterByte 1#8 = true := by native_decide
  have hRdIdx : regIndexFromByte 2#8 = 2#3 := by native_decide
  have hRs1Idx : regIndexFromByte 1#8 = 1#3 := by native_decide
  simp [decodePrimitive?, decodeReg, haltOpcode, addiOpcode, addOpcode, lbOpcode, sbOpcode,
    beqOpcode, gotoOpcode, slliOpcode, hRd, hRs1, hRdIdx, hRs1Idx]
  rfl

example : decodePrimitive? { op := slliOpcode, a := 8#8, b := 1#8, c := 0#8 } =
    .error (.invalidRegister "rd" 8#8) := by
  have hRd : validRegisterByte 8#8 = false := by native_decide
  simp [decodePrimitive?, decodeReg, haltOpcode, addiOpcode, addOpcode, lbOpcode, sbOpcode,
    beqOpcode, gotoOpcode, slliOpcode, hRd]
  rfl

example : decodePrimitive? { op := srliOpcode, a := 2#8, b := 1#8, c := 0x20#8 } =
    .ok (.srli 2#3 1#3 0x20#8) := by
  have hRd : validRegisterByte 2#8 = true := by native_decide
  have hRs1 : validRegisterByte 1#8 = true := by native_decide
  have hRdIdx : regIndexFromByte 2#8 = 2#3 := by native_decide
  have hRs1Idx : regIndexFromByte 1#8 = 1#3 := by native_decide
  simp [decodePrimitive?, decodeReg, haltOpcode, addiOpcode, addOpcode, lbOpcode, sbOpcode,
    beqOpcode, gotoOpcode, slliOpcode, srliOpcode, hRd, hRs1, hRdIdx, hRs1Idx]
  rfl

example : decodePrimitive? { op := srliOpcode, a := 8#8, b := 1#8, c := 0#8 } =
    .error (.invalidRegister "rd" 8#8) := by
  have hRd : validRegisterByte 8#8 = false := by native_decide
  simp [decodePrimitive?, decodeReg, haltOpcode, addiOpcode, addOpcode, lbOpcode, sbOpcode,
    beqOpcode, gotoOpcode, slliOpcode, srliOpcode, hRd]
  rfl

example : decodePrimitive? { op := sraiOpcode, a := 2#8, b := 1#8, c := 0x20#8 } =
    .ok (.srai 2#3 1#3 0x20#8) := by
  have hRd : validRegisterByte 2#8 = true := by native_decide
  have hRs1 : validRegisterByte 1#8 = true := by native_decide
  have hRdIdx : regIndexFromByte 2#8 = 2#3 := by native_decide
  have hRs1Idx : regIndexFromByte 1#8 = 1#3 := by native_decide
  simp [decodePrimitive?, decodeReg, haltOpcode, addiOpcode, addOpcode, lbOpcode, sbOpcode,
    beqOpcode, gotoOpcode, slliOpcode, srliOpcode, sraiOpcode, hRd, hRs1, hRdIdx, hRs1Idx]
  rfl

example : decodePrimitive? { op := sraiOpcode, a := 8#8, b := 1#8, c := 0#8 } =
    .error (.invalidRegister "rd" 8#8) := by
  have hRd : validRegisterByte 8#8 = false := by native_decide
  simp [decodePrimitive?, decodeReg, haltOpcode, addiOpcode, addOpcode, lbOpcode, sbOpcode,
    beqOpcode, gotoOpcode, slliOpcode, srliOpcode, sraiOpcode, hRd]
  rfl

example : decodePrimitive? { op := mulOpcode, a := 3#8, b := 1#8, c := 2#8 } =
    .ok (.mul 3#3 1#3 2#3) := by
  have hRd : validRegisterByte 3#8 = true := by native_decide
  have hRs1 : validRegisterByte 1#8 = true := by native_decide
  have hRs2 : validRegisterByte 2#8 = true := by native_decide
  have hRdIdx : regIndexFromByte 3#8 = 3#3 := by native_decide
  have hRs1Idx : regIndexFromByte 1#8 = 1#3 := by native_decide
  have hRs2Idx : regIndexFromByte 2#8 = 2#3 := by native_decide
  simp [decodePrimitive?, decodeReg, haltOpcode, addiOpcode, addOpcode, lbOpcode, sbOpcode,
    beqOpcode, gotoOpcode, slliOpcode, srliOpcode, sraiOpcode, mulOpcode,
    hRd, hRs1, hRs2, hRdIdx, hRs1Idx, hRs2Idx]
  rfl

example : decodePrimitive? { op := mulOpcode, a := 8#8, b := 1#8, c := 2#8 } =
    .error (.invalidRegister "rd" 8#8) := by
  have hRd : validRegisterByte 8#8 = false := by native_decide
  simp [decodePrimitive?, decodeReg, haltOpcode, addiOpcode, addOpcode, lbOpcode, sbOpcode,
    beqOpcode, gotoOpcode, slliOpcode, srliOpcode, sraiOpcode, mulOpcode, hRd]
  rfl

example : decodePrimitive? { op := mulOpcode, a := 3#8, b := 8#8, c := 2#8 } =
    .error (.invalidRegister "rs1" 8#8) := by
  have hRd : validRegisterByte 3#8 = true := by native_decide
  have hRs1 : validRegisterByte 8#8 = false := by native_decide
  have hRdIdx : regIndexFromByte 3#8 = 3#3 := by native_decide
  simp [decodePrimitive?, decodeReg, haltOpcode, addiOpcode, addOpcode, lbOpcode, sbOpcode,
    beqOpcode, gotoOpcode, slliOpcode, srliOpcode, sraiOpcode, mulOpcode,
    hRd, hRs1, hRdIdx]
  rfl

example : decodePrimitive? { op := mulOpcode, a := 3#8, b := 1#8, c := 8#8 } =
    .error (.invalidRegister "rs2" 8#8) := by
  have hRd : validRegisterByte 3#8 = true := by native_decide
  have hRs1 : validRegisterByte 1#8 = true := by native_decide
  have hRs2 : validRegisterByte 8#8 = false := by native_decide
  have hRdIdx : regIndexFromByte 3#8 = 3#3 := by native_decide
  have hRs1Idx : regIndexFromByte 1#8 = 1#3 := by native_decide
  simp [decodePrimitive?, decodeReg, haltOpcode, addiOpcode, addOpcode, lbOpcode, sbOpcode,
    beqOpcode, gotoOpcode, slliOpcode, srliOpcode, sraiOpcode, mulOpcode,
    hRd, hRs1, hRs2, hRdIdx, hRs1Idx]
  rfl

example : decodePrimitive? { op := addiOpcode, a := 8#8, b := 0#8, c := 0#8 } =
    .error (.invalidRegister "rd" 8#8) := by
  simp [decodePrimitive?, decodeReg, validRegisterByte, haltOpcode, addiOpcode,
    byteWidth, numRegs] <;>
  rfl

example : decodePrimitive? { op := addOpcode, a := 0#8, b := 1#8, c := 9#8 } =
    .error (.invalidRegister "rs2" 9#8) := by
  simp [decodePrimitive?, decodeReg, validRegisterByte, regIndexFromByte,
    haltOpcode, addiOpcode, addOpcode, byteWidth, numRegs] <;>
  rfl

end Encoding
end Programmable
end TinyMemory
end Examples

end QfAbv
end LTS
end Ghot
