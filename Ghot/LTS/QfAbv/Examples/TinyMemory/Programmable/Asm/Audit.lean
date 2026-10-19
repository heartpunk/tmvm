import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.TestSupport

/-!
Executable audit evidence for the programmable TinyMemory assembler.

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

example : resultEq (parseReg "x0") (.ok 0#3) = true := by native_decide
example : resultEq (parseReg "x7") (.ok 7#3) = true := by native_decide
example : resultEq (parseReg "x8") (.error (.badRegister "x8")) = true := by native_decide
example : resultEq (parseReg "X1") (.error (.badRegister "X1")) = true := by native_decide

example :
    ["x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7"].map parseRegOption =
      [some 0#3, some 1#3, some 2#3, some 3#3,
        some 4#3, some 5#3, some 6#3, some 7#3] := by
  native_decide

example : resultEq (parseSignedByteField "-1") (.ok 0xff#8) = true := by native_decide
example : resultEq (parseSignedByteField "0xff") (.ok 0xff#8) = true := by native_decide
example : resultEq (parseSignedByteField "127") (.ok 0x7f#8) = true := by native_decide
example : resultEq (parseSignedByteField "-128") (.ok 0x80#8) = true := by native_decide
example : resultEq (parseSignedByteField "128") (.error (.integerOutOfRange "128")) = true := by native_decide
example : resultEq (parseSignedByteField "255") (.error (.integerOutOfRange "255")) = true := by native_decide
example : resultEq (parseSignedByteField "0x100") (.error (.integerOutOfRange "0x100")) = true := by native_decide
example : resultEq (parseSignedByteField "nope") (.error (.badInteger "nope")) = true := by native_decide

example : resultEq (parseRawByteField "0") (.ok 0#8) = true := by native_decide
example : resultEq (parseRawByteField "31") (.ok 31#8) = true := by native_decide
example : resultEq (parseRawByteField "32") (.ok 32#8) = true := by native_decide
example : resultEq (parseRawByteField "255") (.ok 255#8) = true := by native_decide
example : resultEq (parseRawByteField "0xff") (.ok 0xff#8) = true := by native_decide
example : resultEq (parseRawByteField "256") (.error (.integerOutOfRange "256")) = true := by native_decide
example : resultEq (parseRawByteField "-1") (.error (.integerOutOfRange "-1")) = true := by native_decide

example : resultEq (parseSigned24Field "+123") (.ok 0x00007b#24) = true := by native_decide
example : resultEq (parseSigned24Field "-4") (.ok 0xfffffc#24) = true := by native_decide
example : resultEq (parseSigned24Field "0xfffffc") (.ok 0xfffffc#24) = true := by native_decide
example : resultEq (parseSigned24Field "8388607") (.ok 0x7fffff#24) = true := by native_decide
example : resultEq (parseSigned24Field "-8388608") (.ok 0x800000#24) = true := by native_decide
example : resultEq (parseSigned24Field "16777215")
    (.error (.integerOutOfRange "16777215")) = true := by native_decide
example : resultEq (parseSigned24Field "0x1000000")
    (.error (.integerOutOfRange "0x1000000")) = true := by native_decide

example : resultEq (parseMemOperand "0(x1)") (.ok (0#8, 1#3)) = true := by native_decide
example : resultEq (parseMemOperand "-1(x2)") (.ok (0xff#8, 2#3)) = true := by native_decide
example : resultEq (parseMemOperand "0( x1)") (.error (.badOperandSyntax "0( x1)")) = true := by native_decide
example : resultEq (parseMemOperand "0,x1") (.error (.badOperandSyntax "0,x1")) = true := by native_decide

example : resultEq (lowerBranchOffset "fwd" 0 8) (.ok 8#8) = true := by native_decide
example : resultEq (lowerBranchOffset "back" 4 0) (.ok 0xfc#8) = true := by native_decide
example : resultEq (lowerBranchOffset "far" 0 128) (.error (.branchOffsetOutOfRange "far" 128)) = true := by native_decide
example : resultEq (lowerBranchOffset "bad" 0 2) (.error (.misalignedBranchTarget "bad" 2)) = true := by native_decide

example : resultEq (lowerGotoOffset "fwd" 0 572) (.ok 0x00023c#24) = true := by native_decide
example : resultEq (lowerGotoOffset "back" 4 0) (.ok 0xfffffc#24) = true := by native_decide
example : resultEq (lowerGotoOffset "far" 0 8388608)
    (.error (.gotoOffsetOutOfRange "far" 8388608)) = true := by native_decide
example : resultEq (lowerGotoOffset "bad" 0 2) (.error (.misalignedBranchTarget "bad" 2)) = true := by native_decide

example : resultEq (assembleProgram "HALT") (.ok [0#8, 0#8, 0#8, 0#8]) = true := by
  native_decide

example : resultEq (assembleProgram "ADDI x1, x0, -1")
    (.ok [addiOpcode, 1#8, 0#8, 0xff#8]) = true := by
  native_decide

example : resultEq (assembleProgram "ADD x3, x1, x2")
    (.ok [addOpcode, 3#8, 1#8, 2#8]) = true := by
  native_decide

example : resultEq (assembleProgram "LB x1, 0(x2)")
    (.ok [lbOpcode, 1#8, 2#8, 0#8]) = true := by
  native_decide

example : resultEq (assembleProgram "SB x1, -1(x2)")
    (.ok [sbOpcode, 1#8, 2#8, 0xff#8]) = true := by
  native_decide

example : resultEq (assembleProgram "BEQ x1, x2, 8")
    (.ok [beqOpcode, 1#8, 2#8, 8#8]) = true := by
  native_decide

example : resultEq (assembleProgram "GOTO +572")
    (.ok [gotoOpcode, 0x3c#8, 0x02#8, 0x00#8]) = true := by
  native_decide

example : resultEq (assembleProgram "GOTO -4")
    (.ok [gotoOpcode, 0xfc#8, 0xff#8, 0xff#8]) = true := by
  native_decide

example : resultEq (assembleProgram "GOTO 0xfffffc")
    (.ok [gotoOpcode, 0xfc#8, 0xff#8, 0xff#8]) = true := by
  native_decide

example : resultEq (assembleProgram "GOTO 2")
    (.ok [gotoOpcode, 0x02#8, 0x00#8, 0x00#8]) = true := by
  native_decide

example : resultEq (assembleProgram "SLLI x2, x1, 0")
    (.ok [slliOpcode, 2#8, 1#8, 0#8]) = true := by
  native_decide

example : resultEq (assembleProgram "SLLI x2, x1, 31")
    (.ok [slliOpcode, 2#8, 1#8, 31#8]) = true := by
  native_decide

example : resultEq (assembleProgram "SLLI x2, x1, 32")
    (.ok [slliOpcode, 2#8, 1#8, 32#8]) = true := by
  native_decide

example : resultEq (assembleProgram "SLLI x2, x1, 255")
    (.ok [slliOpcode, 2#8, 1#8, 255#8]) = true := by
  native_decide

example : resultEq (assembleProgram "SLLI x2, x1, 0xff")
    (.ok [slliOpcode, 2#8, 1#8, 0xff#8]) = true := by
  native_decide

example : resultEq (assembleProgram "SLLI x8, x1, 1") (.error (.badRegister "x8")) = true := by
  native_decide

example : resultEq (assembleProgram "SLLI x2, x1") (.error (.badOperandCount "SLLI")) = true := by
  native_decide

example : resultEq (assembleProgram "SLLI x2, x1, 256") (.error (.integerOutOfRange "256")) = true := by
  native_decide

example : resultEq (assembleProgram "SRLI x2, x1, 0")
    (.ok [srliOpcode, 2#8, 1#8, 0#8]) = true := by
  native_decide

example : resultEq (assembleProgram "SRLI x2, x1, 31")
    (.ok [srliOpcode, 2#8, 1#8, 31#8]) = true := by
  native_decide

example : resultEq (assembleProgram "SRLI x2, x1, 32")
    (.ok [srliOpcode, 2#8, 1#8, 32#8]) = true := by
  native_decide

example : resultEq (assembleProgram "SRLI x2, x1, 255")
    (.ok [srliOpcode, 2#8, 1#8, 255#8]) = true := by
  native_decide

example : resultEq (assembleProgram "SRLI x2, x1, 0xff")
    (.ok [srliOpcode, 2#8, 1#8, 0xff#8]) = true := by
  native_decide

example : resultEq (assembleProgram "SRLI x8, x1, 1") (.error (.badRegister "x8")) = true := by
  native_decide

example : resultEq (assembleProgram "SRLI x2, x1") (.error (.badOperandCount "SRLI")) = true := by
  native_decide

example : resultEq (assembleProgram "SRLI x2, x1, 256") (.error (.integerOutOfRange "256")) = true := by
  native_decide

example : resultEq (assembleProgram "SRAI x2, x1, 0")
    (.ok [sraiOpcode, 2#8, 1#8, 0#8]) = true := by
  native_decide

example : resultEq (assembleProgram "SRAI x2, x1, 31")
    (.ok [sraiOpcode, 2#8, 1#8, 31#8]) = true := by
  native_decide

example : resultEq (assembleProgram "SRAI x2, x1, 32")
    (.ok [sraiOpcode, 2#8, 1#8, 32#8]) = true := by
  native_decide

example : resultEq (assembleProgram "SRAI x2, x1, 255")
    (.ok [sraiOpcode, 2#8, 1#8, 255#8]) = true := by
  native_decide

example : resultEq (assembleProgram "SRAI x2, x1, 0xff")
    (.ok [sraiOpcode, 2#8, 1#8, 0xff#8]) = true := by
  native_decide

example : resultEq (assembleProgram "SRAI x8, x1, 1") (.error (.badRegister "x8")) = true := by
  native_decide

example : resultEq (assembleProgram "SRAI x2, x1") (.error (.badOperandCount "SRAI")) = true := by
  native_decide

example : resultEq (assembleProgram "SRAI x2, x1, 256") (.error (.integerOutOfRange "256")) = true := by
  native_decide

example : resultEq (assembleProgram "MUL x3, x1, x2")
    (.ok [mulOpcode, 3#8, 1#8, 2#8]) = true := by
  native_decide

example : resultEq (assembleProgram "MUL x8, x1, x2") (.error (.badRegister "x8")) = true := by
  native_decide

example : resultEq (assembleProgram "MUL x3, x8, x2") (.error (.badRegister "x8")) = true := by
  native_decide

example : resultEq (assembleProgram "MUL x3, x1, x8") (.error (.badRegister "x8")) = true := by
  native_decide

example : resultEq (assembleProgram "MUL x3, x1") (.error (.badOperandCount "MUL")) = true := by
  native_decide

example : resultEq (assembleProgram "  # comment\nADDI x1, x0, 1 ; trailing\n\nHALT")
    (.ok [addiOpcode, 1#8, 0#8, 1#8, 0#8, 0#8, 0#8, 0#8]) = true := by
  native_decide

example : resultEq (assembleProgram "WUT x1") (.error (.unknownMnemonic "WUT")) = true := by
  native_decide

example : resultEq (assembleProgram "ADDI x1, x0") (.error (.badOperandCount "ADDI")) = true := by
  native_decide

example : resultEq (assembleProgram "ADDI x8, x0, 1") (.error (.badRegister "x8")) = true := by
  native_decide

example : resultEq (assembleProgram "LB x1, 0, x2") (.error (.badOperandCount "LB")) = true := by
  native_decide

example : resultEq (assembleProgram "BEQ x1, x2, 0xff")
    (.ok [beqOpcode, 1#8, 2#8, 0xff#8]) = true := by
  native_decide

example : resultEq (assembleProgram "BEQ x1, x2, 255")
    (.error (.integerOutOfRange "255")) = true := by
  native_decide

example : resultEq (assembleProgram "done: HALT")
    (.ok [haltOpcode, 0#8, 0#8, 0#8]) = true := by
  native_decide

example : resultEq (assembleProgram "BEQ x0, x0, done\nHALT\ndone: HALT")
    (.ok [beqOpcode, 0#8, 0#8, 8#8,
      haltOpcode, 0#8, 0#8, 0#8,
      haltOpcode, 0#8, 0#8, 0#8]) = true := by
  native_decide

/-- Regression check: branch labels are relative to the BEQ pc, not `pc + 4`. -/
example : resultEq (assembleProgram "BEQ x0, x0, next\nnext: HALT")
    (.ok [beqOpcode, 0#8, 0#8, 4#8,
      haltOpcode, 0#8, 0#8, 0#8]) = true := by
  native_decide

/-- Regression check: GOTO labels are relative to the GOTO pc, not `pc + 4`. -/
example : resultEq (assembleProgram "GOTO next\nnext: HALT")
    (.ok [gotoOpcode, 4#8, 0#8, 0#8,
      haltOpcode, 0#8, 0#8, 0#8]) = true := by
  native_decide

example : resultEq (assembleProgram "loop: ADDI x1, x1, -1\nBEQ x1, x0, loop")
    (.ok [addiOpcode, 1#8, 1#8, 0xff#8,
      beqOpcode, 1#8, 0#8, 0xfc#8]) = true := by
  native_decide

example : resultEq (assembleProgram "BEQ x0, x0, missing")
    (.error (.missingLabel "missing")) = true := by
  native_decide

example : resultEq (assembleProgram "x: HALT\nx: HALT")
    (.error (.duplicateLabel "x")) = true := by
  native_decide

example : resultEq (assembleProgram "BEQ x0, x0, 1bad")
    (.error (.badInteger "1bad")) = true := by
  native_decide

example : resultEq (assembleProgram "LI x1, -1")
    (.ok [addiOpcode, 1#8, 0#8, 0xff#8]) = true := by
  native_decide

example : resultEq (assembleProgram "MOV x2, x1")
    (.ok [addiOpcode, 2#8, 1#8, 0#8]) = true := by
  native_decide

example : resultEq (assembleProgram "BEQZ x3, done\nHALT\ndone: HALT")
    (.ok [beqOpcode, 3#8, 0#8, 8#8,
      haltOpcode, 0#8, 0#8, 0#8,
      haltOpcode, 0#8, 0#8, 0#8]) = true := by
  native_decide

example : resultEq (assembleProgram "JMP done\nHALT\ndone: HALT")
    (.ok [beqOpcode, 0#8, 0#8, 8#8,
      haltOpcode, 0#8, 0#8, 0#8,
      haltOpcode, 0#8, 0#8, 0#8]) = true := by
  native_decide

/-- Pseudoinstruction labels use the same current-pc BEQ convention. -/
example : resultEq (assembleProgram "JMP next\nnext: HALT")
    (.ok [beqOpcode, 0#8, 0#8, 4#8,
      haltOpcode, 0#8, 0#8, 0#8]) = true := by
  native_decide

example : resultEq (assembleProgram "JMP missing")
    (.error (.missingLabel "missing")) = true := by
  native_decide

example : resultEq (assembleProgram "GOTO missing")
    (.error (.missingLabel "missing")) = true := by
  native_decide

example : resultEq (assembleProgram "BEQZ x1, missing")
    (.error (.missingLabel "missing")) = true := by
  native_decide

example : resultEq (assembleProgram
    ("JMP far\n" ++ String.intercalate "\n" (List.replicate 32 "HALT") ++ "\nfar: HALT"))
    (.error (.branchOffsetOutOfRange "far" 132)) = true := by
  native_decide

example : resultEq (assembleProgram
    ("BEQZ x1, far\n" ++ String.intercalate "\n" (List.replicate 32 "HALT") ++ "\nfar: HALT"))
    (.error (.branchOffsetOutOfRange "far" 132)) = true := by
  native_decide

example : resultEq (assembleProgram
    ("GOTO far\n" ++ String.intercalate "\n" (List.replicate 32 "HALT") ++ "\nfar: HALT"))
    (.ok ([gotoOpcode, 132#8, 0#8, 0#8] ++
      (List.replicate 32 [haltOpcode, 0#8, 0#8, 0#8]).flatMap id ++
      [haltOpcode, 0#8, 0#8, 0#8])) = true := by
  native_decide


end Asm
end Programmable
end TinyMemory
end Examples
end QfAbv
end LTS
end Ghot
