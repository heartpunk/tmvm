import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.String
import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.Syntax

/-!
Atomic text and operand parsers for the programmable TinyMemory assembler.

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

def trimAsciiString (s : String) : String :=
  s.trimAscii.toString

def isAsciiWhitespace (c : Char) : Bool :=
  c = ' ' || c.toNat = 9 || c.toNat = 10 || c.toNat = 13

def isLineCommentChar (c : Char) : Bool :=
  c = '#' || c = ';'

def stripCommentChars : List Char → List Char
  | [] => []
  | c :: rest => if isLineCommentChar c then [] else c :: stripCommentChars rest

def stripComment (s : String) : String :=
  String.ofList (stripCommentChars s.toList)

def normalizeLine (s : String) : String :=
  trimAsciiString (stripComment s)

def containsChar (needle : Char) (s : String) : Bool :=
  s.toList.any (fun c => c = needle)

/-- Split a nonempty normalized line into the mnemonic and the rest of the line. -/
def splitMnemonic (line : String) : String × String :=
  let rec go (acc : List Char) : List Char → String × String
    | [] => (String.ofList acc.reverse, "")
    | c :: rest =>
        if isAsciiWhitespace c then
          (String.ofList acc.reverse, trimAsciiString (String.ofList rest))
        else
          go (c :: acc) rest
  go [] line.toList

def splitOperands (s : String) : List String :=
  (splitOnChar s ',').map trimAsciiString

def digitVal? (c : Char) : Option Nat :=
  let n := c.toNat
  if 48 ≤ n && n ≤ 57 then some (n - 48)
  else if 65 ≤ n && n ≤ 70 then some (n - 55)
  else if 97 ≤ n && n ≤ 102 then some (n - 87)
  else none

def isDigit (c : Char) : Bool :=
  48 ≤ c.toNat && c.toNat ≤ 57

def isLabelStart (c : Char) : Bool :=
  (65 ≤ c.toNat && c.toNat ≤ 90) ||
    (97 ≤ c.toNat && c.toNat ≤ 122) ||
    c = '_' || c = '.' || c = '$'

def isLabelRest (c : Char) : Bool :=
  isLabelStart c || isDigit c

def validLabelName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: rest => isLabelStart c && rest.all isLabelRest

def numericLikeToken (s : String) : Bool :=
  s.startsWith "-" || s.startsWith "+" || s.startsWith "0x" || s.startsWith "0X" ||
    match s.toList with
    | [] => false
    | c :: _ => isDigit c

def parseDigitsAcc (base : Nat) : List Char → Nat → Option Nat
  | [], acc => some acc
  | c :: rest, acc =>
      match digitVal? c with
      | none => none
      | some d =>
          if d < base then
            parseDigitsAcc base rest (acc * base + d)
          else
            none

def parseDigits (base : Nat) (chars : List Char) : Option Nat :=
  match chars with
  | [] => none
  | _ => parseDigitsAcc base chars 0

def parseDecimalNat? (s : String) : Option Nat :=
  parseDigits 10 s.toList

def parseHexNat? (s : String) : Option Nat :=
  if s.startsWith "0x" || s.startsWith "0X" then
    parseDigits 16 (s.drop 2).toString.toList
  else
    none

def parseSignedDecimal? (s : String) : Option Int :=
  if s.startsWith "-" then
    match parseDecimalNat? (s.drop 1).toString with
    | some n => some (-(Int.ofNat n))
    | none => none
  else
    match parseDecimalNat? s with
    | some n => some (Int.ofNat n)
    | none => none

def parseSignedDecimalWithPlus? (s : String) : Option Int :=
  if s.startsWith "+" then
    match parseDecimalNat? (s.drop 1).toString with
    | some n => some (Int.ofNat n)
    | none => none
  else
    parseSignedDecimal? s

/-- Parse an instruction byte field used as a signed imm8/off8.

Decimal tokens are signed mathematical integers in `[-128,127]`. Hex tokens are
raw byte spellings in `[0x00,0xff]`; e.g. decimal `-1` and hex `0xff` both emit
byte `0xff`, while decimal `255` is rejected. -/
def parseSignedByteField (s : String) : Except AsmError Byte :=
  let token := trimAsciiString s
  if token.startsWith "0x" || token.startsWith "0X" then
    match parseHexNat? token with
    | some n =>
        if n ≤ 255 then
          .ok (BitVec.ofNat byteWidth n)
        else
          .error (.integerOutOfRange token)
    | none => .error (.badInteger token)
  else
    match parseSignedDecimal? token with
    | some i =>
        if (-128 : Int) ≤ i ∧ i ≤ 127 then
          .ok (BitVec.ofInt byteWidth i)
        else
          .error (.integerOutOfRange token)
    | none => .error (.badInteger token)

/-- Parse a raw instruction byte field.

Unlike signed imm8/off8 parsing, decimal tokens are byte values in `[0,255]`.
This is used by shift-immediate payloads where the ISA masks the low five bits
semantically instead of rejecting bytes above `31`. -/
def parseRawByteField (s : String) : Except AsmError Byte :=
  let token := trimAsciiString s
  if token.startsWith "0x" || token.startsWith "0X" then
    match parseHexNat? token with
    | some n =>
        if n ≤ 255 then
          .ok (BitVec.ofNat byteWidth n)
        else
          .error (.integerOutOfRange token)
    | none => .error (.badInteger token)
  else
    match parseSignedDecimalWithPlus? token with
    | some i =>
        if (0 : Int) ≤ i ∧ i ≤ 255 then
          .ok (BitVec.ofInt byteWidth i)
        else
          .error (.integerOutOfRange token)
    | none => .error (.badInteger token)

/-- Parse a raw signed 24-bit GOTO displacement payload.

Decimal tokens are signed mathematical integers in `[-8388608,8388607]`, with
an optional leading `+`. Hex tokens are raw 24-bit two's-complement payload
spellings in `[0x000000,0xffffff]`; decimal `-4` and hex `0xfffffc` both emit
payload `0xfffffc`, while decimal `16777215` is rejected. -/
def parseSigned24Field (s : String) : Except AsmError (BitVec 24) :=
  let token := trimAsciiString s
  if token.startsWith "0x" || token.startsWith "0X" then
    match parseHexNat? token with
    | some n =>
        if n ≤ 0xffffff then
          .ok (BitVec.ofNat 24 n)
        else
          .error (.integerOutOfRange token)
    | none => .error (.badInteger token)
  else
    match parseSignedDecimalWithPlus? token with
    | some i =>
        if (-8388608 : Int) ≤ i ∧ i ≤ 8388607 then
          .ok (BitVec.ofInt 24 i)
        else
          .error (.integerOutOfRange token)
    | none => .error (.badInteger token)
def parseReg (s : String) : Except AsmError RegIndex :=
  match trimAsciiString s with
  | "x0" => .ok 0#3
  | "x1" => .ok 1#3
  | "x2" => .ok 2#3
  | "x3" => .ok 3#3
  | "x4" => .ok 4#3
  | "x5" => .ok 5#3
  | "x6" => .ok 6#3
  | "x7" => .ok 7#3
  | other => .error (.badRegister other)

/-- Parse `off8(base)` memory operands. Inner spaces are intentionally rejected;
spaces around commas are handled by operand trimming. -/
def parseMemOperand (s : String) : Except AsmError (Byte × RegIndex) :=
  let operand := trimAsciiString s
  match splitOnChar operand '(' with
  | [off, baseWithClose] =>
      if baseWithClose.endsWith ")" then
        let baseText := (baseWithClose.dropEnd 1).toString
        if off = trimAsciiString off && baseText = trimAsciiString baseText then do
          let off8 ← parseSignedByteField off
          let base ← parseReg baseText
          .ok (off8, base)
        else
          .error (.badOperandSyntax operand)
      else
        .error (.badOperandSyntax operand)
  | _ => .error (.badOperandSyntax operand)

def parseBranchOperand (s : String) : Except AsmError BranchOperand :=
  let token := trimAsciiString s
  match parseSignedByteField token with
  | .ok off8 => .ok (.raw off8)
  | .error err =>
      if !numericLikeToken token && validLabelName token then
        .ok (.label token)
      else
        .error err

def parseGotoOperand (s : String) : Except AsmError GotoOperand :=
  let token := trimAsciiString s
  match parseSigned24Field token with
  | .ok off24 => .ok (.raw off24)
  | .error err =>
      if !numericLikeToken token && validLabelName token then
        .ok (.label token)
      else
        .error err


end Asm
end Programmable
end TinyMemory
end Examples
end QfAbv
end LTS
end Ghot
