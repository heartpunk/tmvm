import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.Correctness.Program
import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Concrete

namespace Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable

namespace Asm.Correctness

private theorem trimAsciiString_eq_self (source : String)
    (hFirst : source.toList.head?.any Char.isWhitespace = false)
    (hLast : source.toList.getLast?.any Char.isWhitespace = false) :
    Asm.trimAsciiString source = source := by
  have hFirst' : source.startsWith Char.isWhitespace = false := by
    simpa [String.startsWith_bool_eq_head?] using hFirst
  have hLast' : source.endsWith Char.isWhitespace = false := by
    simpa [String.endsWith_bool_eq_getLast?] using hLast
  unfold Asm.trimAsciiString String.trimAscii String.Slice.trimAscii
    String.Slice.trimAsciiStart String.Slice.trimAsciiEnd
  rw [String.Slice.dropWhile_eq_self]
  · rw [String.Slice.dropEndWhile_eq_self]
    · simp
    · simpa using hLast'
  · simpa using hFirst'

private theorem trimAsciiString_x0 : Asm.trimAsciiString "x0" = "x0" := by
  exact trimAsciiString_eq_self "x0" (by decide) (by decide)

private theorem trimAsciiString_zero : Asm.trimAsciiString "0" = "0" := by
  exact trimAsciiString_eq_self "0" (by decide) (by decide)

private theorem trimAsciiString_mem : Asm.trimAsciiString "0(x0)" = "0(x0)" := by
  exact trimAsciiString_eq_self "0(x0)" (by decide) (by decide)

private theorem trimAsciiString_regsImm : Asm.trimAsciiString "x0,x0,0" = "x0,x0,0" := by
  exact trimAsciiString_eq_self "x0,x0,0" (by decide) (by decide)

private theorem trimAsciiString_regs : Asm.trimAsciiString "x0,x0,x0" = "x0,x0,x0" := by
  exact trimAsciiString_eq_self "x0,x0,x0" (by decide) (by decide)

private theorem trimAsciiString_memArgs : Asm.trimAsciiString "x0,0(x0)" = "x0,0(x0)" := by
  exact trimAsciiString_eq_self "x0,0(x0)" (by decide) (by decide)

private theorem trimAsciiString_regImm : Asm.trimAsciiString "x0,0" = "x0,0" := by
  exact trimAsciiString_eq_self "x0,0" (by decide) (by decide)

private theorem trimAsciiString_twoRegs : Asm.trimAsciiString "x0,x0" = "x0,x0" := by
  exact trimAsciiString_eq_self "x0,x0" (by decide) (by decide)

private theorem splitOnChar_mem :
    Asm.splitOnChar "0(x0)" '(' = ["0", "x0)"] := by
  rw [Asm.splitOnChar_model]
  decide

private theorem x0Close_endsWith : "x0)".endsWith ")" = true := by
  rw [← String.endsWith_toSlice, String.Slice.endsWith_string_iff]
  decide

private theorem x0Close_dropEnd : ("x0)".dropEnd 1).copy = "x0" := by
  rw [← String.toList_inj, String.toList_copy_dropEnd]
  decide

private theorem parseReg_zero : Asm.parseReg "x0" = .ok 0 := by
  simp [Asm.parseReg, trimAsciiString_x0]

private theorem parseSignedByte_zero : Asm.parseSignedByteField "0" = .ok 0 := by
  simp [Asm.parseSignedByteField, Asm.parseSignedDecimal?, Asm.parseDecimalNat?,
    Asm.parseDigits, Asm.parseDigitsAcc, Asm.digitVal?, trimAsciiString_zero]

private theorem parseRawByte_zero : Asm.parseRawByteField "0" = .ok 0 := by
  simp [Asm.parseRawByteField, Asm.parseSignedDecimalWithPlus?,
    Asm.parseSignedDecimal?, Asm.parseDecimalNat?, Asm.parseDigits,
    Asm.parseDigitsAcc, Asm.digitVal?, trimAsciiString_zero]

private theorem parseSigned24_zero : Asm.parseSigned24Field "0" = .ok 0 := by
  simp [Asm.parseSigned24Field, Asm.parseSignedDecimalWithPlus?,
    Asm.parseSignedDecimal?, Asm.parseDecimalNat?, Asm.parseDigits,
    Asm.parseDigitsAcc, Asm.digitVal?, trimAsciiString_zero]

private theorem parseMem_zero : Asm.parseMemOperand "0(x0)" = .ok (0, 0) := by
  simp [Asm.parseMemOperand, splitOnChar_mem, x0Close_endsWith, x0Close_dropEnd,
    Asm.parseSignedByteField, Asm.parseSignedDecimal?, Asm.parseDecimalNat?,
    Asm.parseDigits, Asm.parseDigitsAcc, Asm.digitVal?, Asm.parseReg, byteWidth,
    trimAsciiString_mem, trimAsciiString_zero, trimAsciiString_x0,
    trimAsciiString_eq_self]
  rfl

private theorem parseBranch_zero : Asm.parseBranchOperand "0" = .ok (.raw 0) := by
  simp [Asm.parseBranchOperand, Asm.parseSignedByteField, Asm.parseSignedDecimal?,
    Asm.parseDecimalNat?, Asm.parseDigits, Asm.parseDigitsAcc, Asm.digitVal?,
    trimAsciiString_zero]

private theorem parseGoto_zero : Asm.parseGotoOperand "0" = .ok (.raw 0) := by
  simp [Asm.parseGotoOperand, Asm.parseSigned24Field,
    Asm.parseSignedDecimalWithPlus?, Asm.parseSignedDecimal?,
    Asm.parseDecimalNat?, Asm.parseDigits, Asm.parseDigitsAcc, Asm.digitVal?,
    trimAsciiString_zero]

private theorem splitOnChar_regsImm :
    Asm.splitOnChar "x0,x0,0" ',' = ["x0", "x0", "0"] := by
  rw [Asm.splitOnChar_model]
  decide

private theorem splitOnChar_regs :
    Asm.splitOnChar "x0,x0,x0" ',' = ["x0", "x0", "x0"] := by
  rw [Asm.splitOnChar_model]
  decide

private theorem splitOnChar_memArgs :
    Asm.splitOnChar "x0,0(x0)" ',' = ["x0", "0(x0)"] := by
  rw [Asm.splitOnChar_model]
  decide

private theorem splitOnChar_regImm :
    Asm.splitOnChar "x0,0" ',' = ["x0", "0"] := by
  rw [Asm.splitOnChar_model]
  decide

private theorem splitOnChar_twoRegs :
    Asm.splitOnChar "x0,x0" ',' = ["x0", "x0"] := by
  rw [Asm.splitOnChar_model]
  decide

private theorem splitOnChar_one : Asm.splitOnChar "0" ',' = ["0"] := by
  rw [Asm.splitOnChar_model]
  decide

private theorem splitOperands_regsImm :
    Asm.splitOperands "x0,x0,0" = ["x0", "x0", "0"] := by
  simp [Asm.splitOperands, splitOnChar_regsImm, trimAsciiString_x0, trimAsciiString_zero]

private theorem splitOperands_regs :
    Asm.splitOperands "x0,x0,x0" = ["x0", "x0", "x0"] := by
  simp [Asm.splitOperands, splitOnChar_regs, trimAsciiString_x0]

private theorem splitOperands_memArgs :
    Asm.splitOperands "x0,0(x0)" = ["x0", "0(x0)"] := by
  simp [Asm.splitOperands, splitOnChar_memArgs, trimAsciiString_x0, trimAsciiString_mem]

private theorem splitOperands_regImm :
    Asm.splitOperands "x0,0" = ["x0", "0"] := by
  simp [Asm.splitOperands, splitOnChar_regImm, trimAsciiString_x0, trimAsciiString_zero]

private theorem splitOperands_twoRegs :
    Asm.splitOperands "x0,x0" = ["x0", "x0"] := by
  simp [Asm.splitOperands, splitOnChar_twoRegs, trimAsciiString_x0]

private theorem splitOperands_one : Asm.splitOperands "0" = ["0"] := by
  simp [Asm.splitOperands, splitOnChar_one, trimAsciiString_zero]

theorem regIndexByte_valid (idx : RegIndex) :
    validRegisterByte (Encoding.regIndexByte idx) = true := by
  simp [validRegisterByte, Encoding.regIndexByte, numRegs, byteWidth]
  bv_decide

theorem primitive_opcode_valid (p : Encoding.PrimitiveInstruction) :
    validOpcodeByte (Encoding.encodePrimitive p).op = true := by
  cases p <;> rfl

theorem primitive_opcode_halt_iff (p : Encoding.PrimitiveInstruction) :
    (Encoding.encodePrimitive p).op = haltOpcode ↔
      p = Encoding.PrimitiveInstruction.halt := by
  cases p <;> simp [Encoding.encodePrimitive, haltOpcode, addiOpcode, addOpcode,
    lbOpcode, sbOpcode, beqOpcode, gotoOpcode, slliOpcode, srliOpcode,
    sraiOpcode, mulOpcode]

theorem validOpcode_halt_or_handler (op : Byte)
    (hValid : validOpcodeByte op = true) :
    op = haltOpcode ∨ ∃ kind, Concrete.handlerKindOfOpcode? op = some kind := by
  by_cases hHalt : op = haltOpcode
  · exact Or.inl hHalt
  · exact Or.inr (Concrete.handlerKindOfOpcode_complete op hValid hHalt)

theorem primitive_handler_complete (p : Encoding.PrimitiveInstruction)
    (hNotHalt : p ≠ Encoding.PrimitiveInstruction.halt) :
    ∃ kind, Concrete.handlerKindOfOpcode? (Encoding.encodePrimitive p).op = some kind := by
  apply Concrete.handlerKindOfOpcode_complete
  · exact primitive_opcode_valid p
  · intro hOpcode
    exact hNotHalt ((primitive_opcode_halt_iff p).mp hOpcode)

def canonicalPrimitive : Concrete.HandlerKind → Encoding.PrimitiveInstruction
  | .addi => .addi 0 0 0
  | .add => .add 0 0 0
  | .lb => .lb 0 0 0
  | .sb => .sb 0 0 0
  | .beq => .beq 0 0 0
  | .goto => .goto 0
  | .slli => .slli 0 0 0
  | .srli => .srli 0 0 0
  | .srai => .srai 0 0 0
  | .mul => .mul 0 0 0

def canonicalParsed : Concrete.HandlerKind → Asm.ParsedInstruction
  | .addi => .addi 0 0 0
  | .add => .add 0 0 0
  | .lb => .lb 0 0 0
  | .sb => .sb 0 0 0
  | .beq => .beq 0 0 (.raw 0)
  | .goto => .goto (.raw 0)
  | .slli => .slli 0 0 0
  | .srli => .srli 0 0 0
  | .srai => .srai 0 0 0
  | .mul => .mul 0 0 0

def canonicalSource : Concrete.HandlerKind → String
  | .addi => "ADDI x0,x0,0"
  | .add => "ADD x0,x0,x0"
  | .lb => "LB x0,0(x0)"
  | .sb => "SB x0,0(x0)"
  | .beq => "BEQ x0,x0,0"
  | .goto => "GOTO 0"
  | .slli => "SLLI x0,x0,0"
  | .srli => "SRLI x0,x0,0"
  | .srai => "SRAI x0,x0,0"
  | .mul => "MUL x0,x0,x0"

inductive CanonicalPrimitiveSource :
    Byte → String → Asm.ParsedInstruction → Encoding.PrimitiveInstruction → Prop
  | halt : CanonicalPrimitiveSource haltOpcode "HALT" .halt .halt
  | addi : CanonicalPrimitiveSource addiOpcode "ADDI x0,x0,0"
      (.addi 0 0 0) (.addi 0 0 0)
  | add : CanonicalPrimitiveSource addOpcode "ADD x0,x0,x0"
      (.add 0 0 0) (.add 0 0 0)
  | lb : CanonicalPrimitiveSource lbOpcode "LB x0,0(x0)"
      (.lb 0 0 0) (.lb 0 0 0)
  | sb : CanonicalPrimitiveSource sbOpcode "SB x0,0(x0)"
      (.sb 0 0 0) (.sb 0 0 0)
  | beq : CanonicalPrimitiveSource beqOpcode "BEQ x0,x0,0"
      (.beq 0 0 (.raw 0)) (.beq 0 0 0)
  | goto : CanonicalPrimitiveSource gotoOpcode "GOTO 0"
      (.goto (.raw 0)) (.goto 0)
  | slli : CanonicalPrimitiveSource slliOpcode "SLLI x0,x0,0"
      (.slli 0 0 0) (.slli 0 0 0)
  | srli : CanonicalPrimitiveSource srliOpcode "SRLI x0,x0,0"
      (.srli 0 0 0) (.srli 0 0 0)
  | srai : CanonicalPrimitiveSource sraiOpcode "SRAI x0,x0,0"
      (.srai 0 0 0) (.srai 0 0 0)
  | mul : CanonicalPrimitiveSource mulOpcode "MUL x0,x0,x0"
      (.mul 0 0 0) (.mul 0 0 0)

private theorem canonicalPrimitiveSource_trim {op source parsed primitive}
    (h : CanonicalPrimitiveSource op source parsed primitive) :
    Asm.trimAsciiString source = source := by
  cases h <;> apply trimAsciiString_eq_self <;> decide

theorem canonicalPrimitiveSource_opcode {op source parsed primitive}
    (h : CanonicalPrimitiveSource op source parsed primitive) :
    (Encoding.encodePrimitive primitive).op = op := by
  cases h <;> rfl

theorem canonicalPrimitiveSource_lowers {op source parsed primitive}
    (h : CanonicalPrimitiveSource op source parsed primitive) :
    Asm.Spec.ParsedToPrimitiveDenotes [] 0 parsed primitive := by
  cases h with
  | halt => exact .halt
  | addi => exact .addi 0 0 0
  | add => exact .add 0 0 0
  | lb => exact .lb 0 0 0
  | sb => exact .sb 0 0 0
  | beq => exact .beq .raw
  | goto => exact .goto .raw
  | slli => exact .slli 0 0 0
  | srli => exact .srli 0 0 0
  | srai => exact .srai 0 0 0
  | mul => exact .mul 0 0 0

theorem canonicalPrimitiveSource_parseInstruction {op source parsed primitive}
    (h : CanonicalPrimitiveSource op source parsed primitive) :
    Asm.parseInstructionText source = .ok parsed := by
  have hTrim := canonicalPrimitiveSource_trim h
  cases h <;>
    simp [Asm.parseInstructionText, Asm.splitMnemonic, Asm.splitMnemonic.go,
      Asm.isAsciiWhitespace, hTrim, trimAsciiString_x0, trimAsciiString_zero,
      trimAsciiString_mem, trimAsciiString_regsImm, trimAsciiString_regs,
      trimAsciiString_memArgs, splitOperands_regsImm,
      splitOperands_regs, splitOperands_memArgs, splitOperands_one, parseReg_zero,
      parseSignedByte_zero, parseRawByte_zero, parseMem_zero, parseBranch_zero,
      parseGoto_zero] <;>
    rfl

theorem canonicalPrimitiveSource_text_denotes {op source parsed primitive}
    (h : CanonicalPrimitiveSource op source parsed primitive) :
    Asm.Spec.InstructionTextDenotes source parsed :=
  parseInstructionText_sound (canonicalPrimitiveSource_parseInstruction h)

private theorem canonicalPrimitiveSource_normalize {op source parsed primitive}
    (h : CanonicalPrimitiveSource op source parsed primitive) :
    Asm.normalizeLine source = source := by
  have hTrim := canonicalPrimitiveSource_trim h
  cases h <;>
    simp [Asm.normalizeLine, Asm.stripComment, Asm.stripCommentChars,
      Asm.isLineCommentChar, hTrim]

private theorem canonicalPrimitiveSource_noColon {op source parsed primitive}
    (h : CanonicalPrimitiveSource op source parsed primitive) :
    Asm.splitOnChar source ':' = [source] := by
  cases h <;> rw [Asm.splitOnChar_model] <;> decide

private theorem canonicalPrimitiveSource_noNewline {op source parsed primitive}
    (h : CanonicalPrimitiveSource op source parsed primitive) :
    Asm.splitOnChar source '\n' = [source] := by
  cases h <;> rw [Asm.splitOnChar_model] <;> decide

private theorem canonicalPrimitiveSource_parseLine {op source parsed primitive}
    (h : CanonicalPrimitiveSource op source parsed primitive) :
    Asm.parseLine source = .ok { label? := none, instr? := some parsed } := by
  rw [Asm.parseLine.eq_1, canonicalPrimitiveSource_normalize h]
  have hNonempty : source.isEmpty = false := by cases h <;> decide
  simp [hNonempty, canonicalPrimitiveSource_noColon h,
    canonicalPrimitiveSource_parseInstruction h]
  rfl

private theorem canonicalPrimitiveSource_exec_lowers {op source parsed primitive}
    (h : CanonicalPrimitiveSource op source parsed primitive) :
    Asm.parsedToPrimitive [] 0 parsed = .ok primitive := by
  cases h <;> rfl

private theorem canonicalPrimitiveSource_collect {op source parsed primitive}
    (h : CanonicalPrimitiveSource op source parsed primitive) :
    Asm.collectLines [source] 1 0 [] [] = .ok ([], [(0, parsed)]) := by
  rw [Asm.collectLines.eq_2, canonicalPrimitiveSource_parseLine h]
  change Asm.collectLines [] 2 instructionBytes [] [(0, parsed)] = _
  rw [Asm.collectLines.eq_1]

theorem canonicalPrimitiveSource_parses {op source parsed primitive}
    (h : CanonicalPrimitiveSource op source parsed primitive) :
    Asm.parseProgram source = .ok [primitive] := by
  rw [Asm.parseProgram, canonicalPrimitiveSource_noNewline h,
    canonicalPrimitiveSource_collect h]
  change Asm.resolveInstructions [] [(0, parsed)] = _
  rw [Asm.resolveInstructions.eq_2, canonicalPrimitiveSource_exec_lowers h,
    Asm.resolveInstructions.eq_1]
  rfl

theorem canonicalHandlerSource (kind : Concrete.HandlerKind) :
    CanonicalPrimitiveSource kind.opcode (canonicalSource kind)
      (canonicalParsed kind) (canonicalPrimitive kind) := by
  cases kind <;> constructor

theorem handlerCanonicalPrimitive_opcode (kind : Concrete.HandlerKind) :
    (Encoding.encodePrimitive (canonicalPrimitive kind)).op = kind.opcode :=
  canonicalPrimitiveSource_opcode (canonicalHandlerSource kind)

theorem handler_has_primitive (kind : Concrete.HandlerKind) :
    ∃ p, (Encoding.encodePrimitive p).op = kind.opcode :=
  ⟨canonicalPrimitive kind, handlerCanonicalPrimitive_opcode kind⟩

theorem validOpcode_has_canonical_source_witness (op : Byte)
    (hValid : validOpcodeByte op = true) :
    ∃ source parsed primitive, CanonicalPrimitiveSource op source parsed primitive := by
  by_cases hHalt : op = haltOpcode
  · subst op
    exact ⟨"HALT", .halt, .halt, .halt⟩
  · obtain ⟨kind, hKind⟩ := Concrete.handlerKindOfOpcode_complete op hValid hHalt
    have hOpcode : kind.opcode = op := Concrete.handlerKindOfOpcode_sound hKind
    refine ⟨canonicalSource kind, canonicalParsed kind, canonicalPrimitive kind, ?_⟩
    rw [← hOpcode]
    exact canonicalHandlerSource kind

theorem validOpcode_has_canonical_text_witness (op : Byte)
    (hValid : validOpcodeByte op = true) :
    ∃ source parsed primitive,
      CanonicalPrimitiveSource op source parsed primitive ∧
      Asm.Spec.InstructionTextDenotes source parsed ∧
      Asm.parseProgram source = .ok [primitive] ∧
      Asm.Spec.ParsedToPrimitiveDenotes [] 0 parsed primitive ∧
      (Encoding.encodePrimitive primitive).op = op := by
  obtain ⟨source, parsed, primitive, hCanonical⟩ :=
    validOpcode_has_canonical_source_witness op hValid
  exact ⟨source, parsed, primitive, hCanonical,
    canonicalPrimitiveSource_text_denotes hCanonical,
    canonicalPrimitiveSource_parses hCanonical,
    canonicalPrimitiveSource_lowers hCanonical,
    canonicalPrimitiveSource_opcode hCanonical⟩

/-! ### Parser-reachable coverage for every parsed instruction constructor -/

/-- A canonical parser-reachable spelling, together with its primitive lowering.

The primitive cases reuse `CanonicalPrimitiveSource`; the four pseudo-instruction
cases are stated separately so adding a new parsed constructor creates an explicit
coverage obligation below. -/
inductive CanonicalParsedSource :
    String → Asm.ParsedInstruction → Encoding.PrimitiveInstruction → Prop where
  | primitive {op source parsed primitive} :
      CanonicalPrimitiveSource op source parsed primitive →
      CanonicalParsedSource source parsed primitive
  | li : CanonicalParsedSource
      "LI x0,0" (.li 0 0) (.addi 0 x0 0)
  | mov : CanonicalParsedSource
      "MOV x0,x0" (.mov 0 0) (.addi 0 0 0)
  | beqz : CanonicalParsedSource
      "BEQZ x0,0" (.beqz 0 (.raw 0)) (.beq 0 x0 0)
  | jmp : CanonicalParsedSource
      "JMP 0" (.jmp (.raw 0)) (.beq x0 x0 0)

private theorem canonicalParsedSource_trim
    (h : CanonicalParsedSource source parsed primitive) :
    Asm.trimAsciiString source = source := by
  cases h with
  | primitive h => exact canonicalPrimitiveSource_trim h
  | li => apply trimAsciiString_eq_self <;> decide
  | mov => apply trimAsciiString_eq_self <;> decide
  | beqz => apply trimAsciiString_eq_self <;> decide
  | jmp => apply trimAsciiString_eq_self <;> decide

theorem canonicalParsedSource_parseInstruction
    (h : CanonicalParsedSource source parsed primitive) :
    Asm.parseInstructionText source = .ok parsed := by
  have hTrim := canonicalParsedSource_trim h
  cases h with
  | primitive h => exact canonicalPrimitiveSource_parseInstruction h
  | li =>
      simp [Asm.parseInstructionText, Asm.splitMnemonic, Asm.splitMnemonic.go,
        Asm.isAsciiWhitespace, hTrim, trimAsciiString_x0, trimAsciiString_zero,
        trimAsciiString_mem, trimAsciiString_regImm, splitOperands_regImm,
        parseReg_zero, parseSignedByte_zero] <;> rfl
  | mov =>
      simp [Asm.parseInstructionText, Asm.splitMnemonic, Asm.splitMnemonic.go,
        Asm.isAsciiWhitespace, hTrim, trimAsciiString_x0, trimAsciiString_twoRegs,
        splitOperands_twoRegs,
        parseReg_zero] <;> rfl
  | beqz =>
      simp [Asm.parseInstructionText, Asm.splitMnemonic, Asm.splitMnemonic.go,
        Asm.isAsciiWhitespace, hTrim, trimAsciiString_x0, trimAsciiString_zero,
        trimAsciiString_regImm, splitOperands_regImm,
        parseReg_zero, parseBranch_zero] <;> rfl
  | jmp =>
      simp [Asm.parseInstructionText, Asm.splitMnemonic, Asm.splitMnemonic.go,
        Asm.isAsciiWhitespace, hTrim, trimAsciiString_zero, splitOperands_one,
        parseBranch_zero] <;> rfl

theorem canonicalParsedSource_text_denotes
    (h : CanonicalParsedSource source parsed primitive) :
    Asm.Spec.InstructionTextDenotes source parsed :=
  parseInstructionText_sound (canonicalParsedSource_parseInstruction h)

theorem canonicalParsedSource_lowers
    (h : CanonicalParsedSource source parsed primitive) :
    Asm.Spec.ParsedToPrimitiveDenotes [] 0 parsed primitive := by
  cases h with
  | primitive h => exact canonicalPrimitiveSource_lowers h
  | li => exact .li 0 0
  | mov => exact .mov 0 0
  | beqz => exact .beqz .raw
  | jmp => exact .jmp .raw

/-- The two instructions use the same parsed-syntax constructor.

The right-hand instruction is the canonical zero-valued sample used to prove
parser reachability. This relation is deliberately exhaustive: a new constructor
of `ParsedInstruction` must receive a case here and in
`parsed_constructor_text_covered`. -/
inductive SameParsedConstructor :
    Asm.ParsedInstruction → Asm.ParsedInstruction → Prop where
  | halt : SameParsedConstructor .halt .halt
  | addi (rd rs1 imm8) : SameParsedConstructor (.addi rd rs1 imm8) (.addi 0 0 0)
  | add (rd rs1 rs2) : SameParsedConstructor (.add rd rs1 rs2) (.add 0 0 0)
  | lb (rd rs1 off8) : SameParsedConstructor (.lb rd rs1 off8) (.lb 0 0 0)
  | sb (rs2 rs1 off8) : SameParsedConstructor (.sb rs2 rs1 off8) (.sb 0 0 0)
  | beq (rs1 rs2 target) :
      SameParsedConstructor (.beq rs1 rs2 target) (.beq 0 0 (.raw 0))
  | goto (target) : SameParsedConstructor (.goto target) (.goto (.raw 0))
  | slli (rd rs1 shamt8) : SameParsedConstructor (.slli rd rs1 shamt8) (.slli 0 0 0)
  | srli (rd rs1 shamt8) : SameParsedConstructor (.srli rd rs1 shamt8) (.srli 0 0 0)
  | srai (rd rs1 shamt8) : SameParsedConstructor (.srai rd rs1 shamt8) (.srai 0 0 0)
  | mul (rd rs1 rs2) : SameParsedConstructor (.mul rd rs1 rs2) (.mul 0 0 0)
  | li (rd imm8) : SameParsedConstructor (.li rd imm8) (.li 0 0)
  | mov (rd rs) : SameParsedConstructor (.mov rd rs) (.mov 0 0)
  | beqz (rs target) : SameParsedConstructor (.beqz rs target) (.beqz 0 (.raw 0))
  | jmp (target) : SameParsedConstructor (.jmp target) (.jmp (.raw 0))

private theorem canonicalParsedSource_payload
    (h : CanonicalParsedSource source sample primitive) :
    CanonicalParsedSource source sample primitive ∧
      Asm.Spec.InstructionTextDenotes source sample ∧
      Asm.Spec.ParsedToPrimitiveDenotes [] 0 sample primitive :=
  ⟨h, canonicalParsedSource_text_denotes h, canonicalParsedSource_lowers h⟩

/-- Every parsed-instruction constructor has a parser-reachable source spelling
whose result lowers to a primitive instruction. -/
theorem parsed_constructor_text_covered (instr : Asm.ParsedInstruction) :
    ∃ source sample primitive,
      SameParsedConstructor instr sample ∧
      CanonicalParsedSource source sample primitive ∧
      Asm.Spec.InstructionTextDenotes source sample ∧
      Asm.Spec.ParsedToPrimitiveDenotes [] 0 sample primitive := by
  cases instr with
  | halt =>
      exact ⟨"HALT", .halt, .halt, .halt,
        canonicalParsedSource_payload (.primitive .halt)⟩
  | addi rd rs1 imm8 =>
      exact ⟨"ADDI x0,x0,0", .addi 0 0 0, .addi 0 0 0, .addi rd rs1 imm8,
        canonicalParsedSource_payload (.primitive .addi)⟩
  | add rd rs1 rs2 =>
      exact ⟨"ADD x0,x0,x0", .add 0 0 0, .add 0 0 0, .add rd rs1 rs2,
        canonicalParsedSource_payload (.primitive .add)⟩
  | lb rd rs1 off8 =>
      exact ⟨"LB x0,0(x0)", .lb 0 0 0, .lb 0 0 0, .lb rd rs1 off8,
        canonicalParsedSource_payload (.primitive .lb)⟩
  | sb rs2 rs1 off8 =>
      exact ⟨"SB x0,0(x0)", .sb 0 0 0, .sb 0 0 0, .sb rs2 rs1 off8,
        canonicalParsedSource_payload (.primitive .sb)⟩
  | beq rs1 rs2 target =>
      exact ⟨"BEQ x0,x0,0", .beq 0 0 (.raw 0), .beq 0 0 0,
        .beq rs1 rs2 target, canonicalParsedSource_payload (.primitive .beq)⟩
  | goto target =>
      exact ⟨"GOTO 0", .goto (.raw 0), .goto 0, .goto target,
        canonicalParsedSource_payload (.primitive .goto)⟩
  | slli rd rs1 shamt8 =>
      exact ⟨"SLLI x0,x0,0", .slli 0 0 0, .slli 0 0 0, .slli rd rs1 shamt8,
        canonicalParsedSource_payload (.primitive .slli)⟩
  | srli rd rs1 shamt8 =>
      exact ⟨"SRLI x0,x0,0", .srli 0 0 0, .srli 0 0 0, .srli rd rs1 shamt8,
        canonicalParsedSource_payload (.primitive .srli)⟩
  | srai rd rs1 shamt8 =>
      exact ⟨"SRAI x0,x0,0", .srai 0 0 0, .srai 0 0 0, .srai rd rs1 shamt8,
        canonicalParsedSource_payload (.primitive .srai)⟩
  | mul rd rs1 rs2 =>
      exact ⟨"MUL x0,x0,x0", .mul 0 0 0, .mul 0 0 0, .mul rd rs1 rs2,
        canonicalParsedSource_payload (.primitive .mul)⟩
  | li rd imm8 =>
      exact ⟨"LI x0,0", .li 0 0, .addi 0 x0 0, .li rd imm8,
        canonicalParsedSource_payload .li⟩
  | mov rd rs =>
      exact ⟨"MOV x0,x0", .mov 0 0, .addi 0 0 0, .mov rd rs,
        canonicalParsedSource_payload .mov⟩
  | beqz rs target =>
      exact ⟨"BEQZ x0,0", .beqz 0 (.raw 0), .beq 0 x0 0, .beqz rs target,
        canonicalParsedSource_payload .beqz⟩
  | jmp target =>
      exact ⟨"JMP 0", .jmp (.raw 0), .beq x0 x0 0, .jmp target,
        canonicalParsedSource_payload .jmp⟩

def ParsedConstructorCovered : Asm.ParsedInstruction → Prop
  | .halt => ∀ labels pc, Asm.Spec.ParsedToPrimitiveDenotes labels pc .halt .halt
  | .addi rd rs1 imm8 => ∀ labels pc,
      Asm.Spec.ParsedToPrimitiveDenotes labels pc (.addi rd rs1 imm8) (.addi rd rs1 imm8)
  | .add rd rs1 rs2 => ∀ labels pc,
      Asm.Spec.ParsedToPrimitiveDenotes labels pc (.add rd rs1 rs2) (.add rd rs1 rs2)
  | .lb rd rs1 off8 => ∀ labels pc,
      Asm.Spec.ParsedToPrimitiveDenotes labels pc (.lb rd rs1 off8) (.lb rd rs1 off8)
  | .sb rs2 rs1 off8 => ∀ labels pc,
      Asm.Spec.ParsedToPrimitiveDenotes labels pc (.sb rs2 rs1 off8) (.sb rs2 rs1 off8)
  | .beq rs1 rs2 target => ∀ labels pc off8,
      Asm.Spec.BranchOperandLoweringDenotes labels pc target off8 →
        Asm.Spec.ParsedToPrimitiveDenotes labels pc (.beq rs1 rs2 target) (.beq rs1 rs2 off8)
  | .goto target => ∀ labels pc off24,
      Asm.Spec.GotoOperandLoweringDenotes labels pc target off24 →
        Asm.Spec.ParsedToPrimitiveDenotes labels pc (.goto target) (.goto off24)
  | .slli rd rs1 shamt8 => ∀ labels pc,
      Asm.Spec.ParsedToPrimitiveDenotes labels pc (.slli rd rs1 shamt8) (.slli rd rs1 shamt8)
  | .srli rd rs1 shamt8 => ∀ labels pc,
      Asm.Spec.ParsedToPrimitiveDenotes labels pc (.srli rd rs1 shamt8) (.srli rd rs1 shamt8)
  | .srai rd rs1 shamt8 => ∀ labels pc,
      Asm.Spec.ParsedToPrimitiveDenotes labels pc (.srai rd rs1 shamt8) (.srai rd rs1 shamt8)
  | .mul rd rs1 rs2 => ∀ labels pc,
      Asm.Spec.ParsedToPrimitiveDenotes labels pc (.mul rd rs1 rs2) (.mul rd rs1 rs2)
  | .li rd imm8 => ∀ labels pc,
      Asm.Spec.ParsedToPrimitiveDenotes labels pc (.li rd imm8) (.addi rd x0 imm8)
  | .mov rd rs => ∀ labels pc,
      Asm.Spec.ParsedToPrimitiveDenotes labels pc (.mov rd rs) (.addi rd rs 0)
  | .beqz rs target => ∀ labels pc off8,
      Asm.Spec.BranchOperandLoweringDenotes labels pc target off8 →
        Asm.Spec.ParsedToPrimitiveDenotes labels pc (.beqz rs target) (.beq rs x0 off8)
  | .jmp target => ∀ labels pc off8,
      Asm.Spec.BranchOperandLoweringDenotes labels pc target off8 →
        Asm.Spec.ParsedToPrimitiveDenotes labels pc (.jmp target) (.beq x0 x0 off8)

theorem parsed_constructor_covered (instr : Asm.ParsedInstruction) :
    ParsedConstructorCovered instr := by
  cases instr with
  | halt => intro labels pc; exact .halt
  | addi rd rs1 imm8 => intro labels pc; exact .addi rd rs1 imm8
  | add rd rs1 rs2 => intro labels pc; exact .add rd rs1 rs2
  | lb rd rs1 off8 => intro labels pc; exact .lb rd rs1 off8
  | sb rs2 rs1 off8 => intro labels pc; exact .sb rs2 rs1 off8
  | beq rs1 rs2 target => intro labels pc off8 h; exact .beq h
  | goto target => intro labels pc off24 h; exact .goto h
  | slli rd rs1 shamt8 => intro labels pc; exact .slli rd rs1 shamt8
  | srli rd rs1 shamt8 => intro labels pc; exact .srli rd rs1 shamt8
  | srai rd rs1 shamt8 => intro labels pc; exact .srai rd rs1 shamt8
  | mul rd rs1 rs2 => intro labels pc; exact .mul rd rs1 rs2
  | li rd imm8 => intro labels pc; exact .li rd imm8
  | mov rd rs => intro labels pc; exact .mov rd rs
  | beqz rs target => intro labels pc off8 h; exact .beqz h
  | jmp target => intro labels pc off8 h; exact .jmp h

def PrimitiveRegisterFieldsValid :
    Encoding.PrimitiveInstruction → Encoding.InstrBytes → Prop
  | .halt, _ => True
  | .addi _ _ _, bytes => validRegisterByte bytes.a = true ∧ validRegisterByte bytes.b = true
  | .add _ _ _, bytes => validRegisterByte bytes.a = true ∧
      validRegisterByte bytes.b = true ∧ validRegisterByte bytes.c = true
  | .lb _ _ _, bytes => validRegisterByte bytes.a = true ∧ validRegisterByte bytes.b = true
  | .sb _ _ _, bytes => validRegisterByte bytes.a = true ∧ validRegisterByte bytes.b = true
  | .beq _ _ _, bytes => validRegisterByte bytes.a = true ∧ validRegisterByte bytes.b = true
  | .goto _, _ => True
  | .slli _ _ _, bytes => validRegisterByte bytes.a = true ∧ validRegisterByte bytes.b = true
  | .srli _ _ _, bytes => validRegisterByte bytes.a = true ∧ validRegisterByte bytes.b = true
  | .srai _ _ _, bytes => validRegisterByte bytes.a = true ∧ validRegisterByte bytes.b = true
  | .mul _ _ _, bytes => validRegisterByte bytes.a = true ∧
      validRegisterByte bytes.b = true ∧ validRegisterByte bytes.c = true

theorem encodedPrimitive_fields (p : Encoding.PrimitiveInstruction) (s : Concrete.State)
    (hBytes : Concrete.instrBytes s = Encoding.encodePrimitive p) :
    Asm.Spec.PrimitiveFieldsDenote p (Concrete.instrBytes s) := by
  rw [hBytes]
  exact Asm.Spec.primitiveFields_encode p

theorem encodedPrimitive_register_fields_valid (p : Encoding.PrimitiveInstruction)
    (s : Concrete.State) (hBytes : Concrete.instrBytes s = Encoding.encodePrimitive p) :
    PrimitiveRegisterFieldsValid p (Concrete.instrBytes s) := by
  rw [hBytes]
  cases p <;> simp [PrimitiveRegisterFieldsValid, Encoding.encodePrimitive, regIndexByte_valid]

theorem encodedPrimitive_opcode (p : Encoding.PrimitiveInstruction) (s : Concrete.State)
    (hBytes : Concrete.instrBytes s = Encoding.encodePrimitive p) :
    Concrete.opByte s = (Encoding.encodePrimitive p).op := by
  simpa [Concrete.instrBytes] using congrArg Encoding.InstrBytes.op hBytes

def PrimitiveDispatchCase : Encoding.PrimitiveInstruction → Concrete.DispatchCase
  | .halt => .halt
  | .addi _ _ _ => .handler .addi
  | .add _ _ _ => .handler .add
  | .lb _ _ _ => .handler .lb
  | .sb _ _ _ => .handler .sb
  | .beq _ _ _ => .handler .beq
  | .goto _ => .handler .goto
  | .slli _ _ _ => .handler .slli
  | .srli _ _ _ => .handler .srli
  | .srai _ _ _ => .handler .srai
  | .mul _ _ _ => .handler .mul

theorem encodedPrimitive_dispatch (p : Encoding.PrimitiveInstruction) (s : Concrete.State)
    (hRunning : s.status = .running) (hAligned : pcAligned s.pc = true)
    (hBytes : Concrete.instrBytes s = Encoding.encodePrimitive p) :
    Concrete.dispatchCase s = PrimitiveDispatchCase p := by
  have hOpcode := encodedPrimitive_opcode p s hBytes
  cases p with
  | halt =>
      apply Concrete.dispatchCase_halt_of_running s hRunning hAligned
      simpa [Encoding.encodePrimitive] using hOpcode
  | addi rd rs1 imm8 =>
      apply Concrete.dispatchCase_handler_addi_of_running s hRunning hAligned
      simpa [Encoding.encodePrimitive] using hOpcode
  | add rd rs1 rs2 =>
      apply Concrete.dispatchCase_handler_add_of_running s hRunning hAligned
      simpa [Encoding.encodePrimitive] using hOpcode
  | lb rd rs1 off8 =>
      apply Concrete.dispatchCase_handler_lb_of_running s hRunning hAligned
      simpa [Encoding.encodePrimitive] using hOpcode
  | sb rs2 rs1 off8 =>
      apply Concrete.dispatchCase_handler_sb_of_running s hRunning hAligned
      simpa [Encoding.encodePrimitive] using hOpcode
  | beq rs1 rs2 off8 =>
      apply Concrete.dispatchCase_handler_beq_of_running s hRunning hAligned
      simpa [Encoding.encodePrimitive] using hOpcode
  | goto off24 =>
      apply Concrete.dispatchCase_handler_goto_of_running s hRunning hAligned
      simpa [Encoding.encodePrimitive] using hOpcode
  | slli rd rs1 shamt8 =>
      apply Concrete.dispatchCase_handler_slli_of_running s hRunning hAligned
      simpa [Encoding.encodePrimitive] using hOpcode
  | srli rd rs1 shamt8 =>
      apply Concrete.dispatchCase_handler_srli_of_running s hRunning hAligned
      simpa [Encoding.encodePrimitive] using hOpcode
  | srai rd rs1 shamt8 =>
      apply Concrete.dispatchCase_handler_srai_of_running s hRunning hAligned
      simpa [Encoding.encodePrimitive] using hOpcode
  | mul rd rs1 rs2 =>
      apply Concrete.dispatchCase_handler_mul_of_running s hRunning hAligned
      simpa [Encoding.encodePrimitive] using hOpcode

theorem encodedPrimitive_step (p : Encoding.PrimitiveInstruction) (s : Concrete.State)
    (hRunning : s.status = .running) (hAligned : pcAligned s.pc = true)
    (hBytes : Concrete.instrBytes s = Encoding.encodePrimitive p) :
    ∃ t, Concrete.step s = some t := by
  have hDispatch := encodedPrimitive_dispatch p s hRunning hAligned hBytes
  cases p with
  | halt => exact ⟨Concrete.haltedState s, Concrete.step_halt s hDispatch⟩
  | addi => exact ⟨Concrete.addiHandler s, Concrete.step_addi s hDispatch⟩
  | add => exact ⟨Concrete.addHandler s, Concrete.step_add s hDispatch⟩
  | lb => exact ⟨Concrete.lbHandler s, Concrete.step_lb s hDispatch⟩
  | sb => exact ⟨Concrete.sbHandler s, Concrete.step_sb s hDispatch⟩
  | beq => exact ⟨Concrete.beqHandler s, Concrete.step_beq s hDispatch⟩
  | goto => exact ⟨Concrete.gotoHandler s, Concrete.step_goto s hDispatch⟩
  | slli => exact ⟨Concrete.slliHandler s, Concrete.step_slli s hDispatch⟩
  | srli => exact ⟨Concrete.srliHandler s, Concrete.step_srli s hDispatch⟩
  | srai => exact ⟨Concrete.sraiHandler s, Concrete.step_srai s hDispatch⟩
  | mul => exact ⟨Concrete.mulHandler s, Concrete.step_mul s hDispatch⟩

theorem encodedPrimitive_step_to_C
    (p : Encoding.PrimitiveInstruction) (s : Concrete.State)
    (hRunning : s.status = .running) (hAligned : pcAligned s.pc = true)
    (hBytes : Concrete.instrBytes s = Encoding.encodePrimitive p) :
    ∃ t tr,
      Concrete.step s = some t ∧
      C.toLTS.Tr (Concrete.toConfig s) tr (Concrete.toConfig t) := by
  obtain ⟨t, hStep⟩ := encodedPrimitive_step p s hRunning hAligned hBytes
  obtain ⟨tr, hTr⟩ := Concrete.step_sound_to_C hStep
  exact ⟨t, tr, hStep, hTr⟩

end Asm.Correctness

end Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable
