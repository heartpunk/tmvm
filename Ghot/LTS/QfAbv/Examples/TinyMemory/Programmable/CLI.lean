import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Runner

/-!
Minimal CLI for programmable TinyMemory.

The default `tinymemory` executable path routes through the programmable
assembler/loader/runner. Raw hex loading bypasses parsing but still executes via
`Runner.runBytes`, which delegates stepping to the authoritative programmable
STS.
-/

namespace Ghot
namespace LTS
namespace QfAbv

open _root_.Ghot.QfAbv

namespace Examples
namespace TinyMemory
namespace Programmable
namespace CLI

open Loader Runner

def digitVal? (c : Char) : Option Nat :=
  let n := c.toNat
  if 48 ≤ n && n ≤ 57 then some (n - 48)
  else if 65 ≤ n && n ≤ 70 then some (n - 55)
  else if 97 ≤ n && n ≤ 102 then some (n - 87)
  else none

def parseDigits (base : Nat) (chars : List Char) : Option Nat :=
  let rec go : List Char → Nat → Option Nat
    | [], acc => some acc
    | c :: rest, acc =>
        match digitVal? c with
        | none => none
        | some d => if d < base then go rest (acc * base + d) else none
  match chars with
  | [] => none
  | _ => go chars 0

def parseNat? (s : String) : Option Nat :=
  if s.startsWith "0x" || s.startsWith "0X" then
    parseDigits 16 (s.drop 2).toString.toList
  else
    parseDigits 10 s.toList

def parseNat (what s : String) : Except String Nat :=
  match parseNat? s with
  | some n => .ok n
  | none => .error s!"could not parse {what}: {s}"

def parseAddr (what s : String) : Except String Addr := do
  let n ← parseNat what s
  .ok (BitVec.ofNat addrWidth n)

def parseWord (what s : String) : Except String Word := do
  let n ← parseNat what s
  .ok (BitVec.ofNat wordWidth n)

def parseByte (what s : String) : Except String Byte := do
  let n ← parseNat what s
  if n ≤ 255 then .ok (BitVec.ofNat byteWidth n)
  else .error s!"{what} out of byte range: {s}"

def parseReg (s : String) : Except String RegIndex :=
  match Asm.parseReg s with
  | .ok reg => .ok reg
  | .error _ => .error s!"bad register: {s}"

def splitByteSpecs (s : String) : List String :=
  ((s.splitOn ",").flatMap fun chunk => chunk.splitOn " ").map Asm.trimAsciiString |>.filter (fun x => !x.isEmpty)

def parseRawHexBytes (s : String) : Except String (List Byte) :=
  let rec go : List String → Except String (List Byte)
    | [] => .ok []
    | token :: rest => do
        let b ← parseByte "raw byte" token
        let bs ← go rest
        .ok (b :: bs)
  go (splitByteSpecs s)

def parseRegOverride (s : String) : Except String RegOverride :=
  match s.splitOn "=" with
  | [regText, valueText] => do
      let reg ← parseReg regText
      let value ← parseWord "register value" valueText
      .ok { reg := reg, value := value }
  | _ => .error s!"register override must be xN=VALUE, got: {s}"

def parseMemOverride (s : String) : Except String DataOverride :=
  match s.splitOn "=" with
  | [addrText, valueText] => do
      let addr ← parseAddr "memory address" addrText
      let value ← parseByte "memory byte" valueText
      .ok { addr := addr, value := value }
  | _ => .error s!"memory override must be ADDR=BYTE, got: {s}"

structure RunOptions where
  program? : Option String := none
  rawBytes? : Option (List Byte) := none
  load : LoadOptions := {}
  maxSteps : Nat := 64
  trace : Bool := false

def parseRunArgs : List String → RunOptions → Except String RunOptions
  | [], opts => .ok opts
  | "--trace" :: rest, opts => parseRunArgs rest { opts with trace := true }
  | "--allow-code-data-overlap" :: rest, opts =>
      parseRunArgs rest { opts with load := { opts.load with allowCodeDataOverlap := true } }
  | "--max-steps" :: value :: rest, opts => do
      let maxSteps ← parseNat "max steps" value
      parseRunArgs rest { opts with maxSteps := maxSteps }
  | "--entry" :: value :: rest, opts => do
      let entry ← parseAddr "entry" value
      parseRunArgs rest { opts with load := { opts.load with entry? := some entry } }
  | "--base" :: value :: rest, opts => do
      let base ← parseAddr "base" value
      parseRunArgs rest { opts with load := { opts.load with base := base } }
  | "--reg" :: spec :: rest, opts => do
      let reg ← parseRegOverride spec
      parseRunArgs rest { opts with load := { opts.load with regs := opts.load.regs ++ [reg] } }
  | "--mem" :: spec :: rest, opts => do
      let entry ← parseMemOverride spec
      parseRunArgs rest { opts with load := { opts.load with data := opts.load.data ++ [entry] } }
  | "--raw-hex" :: spec :: rest, opts => do
      let bytes ← parseRawHexBytes spec
      parseRunArgs rest { opts with rawBytes? := some bytes }
  | flag :: _, _ =>
      if flag.startsWith "--" then .error s!"unknown or incomplete option: {flag}"
      else .error s!"unexpected extra argument: {flag}"

def parseCommandArgs : List String → Except String RunOptions
  | [] => .error "missing PROGRAM path or --raw-hex BYTES"
  | "--raw-hex" :: spec :: rest => do
      let bytes ← parseRawHexBytes spec
      parseRunArgs rest { rawBytes? := some bytes }
  | program :: rest => parseRunArgs rest { program? := some program }

def statusName : Status → String
  | .running => "running"
  | .halted => "halted"
  | .stuck reason => s!"stuck({repr reason})"

def formatRegs (regs : Regs) : String :=
  String.intercalate " "
    ((List.range numRegs).map fun n =>
      let idx : RegIndex := BitVec.ofNat regIndexWidth n
      s!"x{n}={(readReg regs idx).toNat}")

def formatConfig (cfg : Config Status Γ) : String :=
  s!"control={statusName cfg.control} pc={(Runner.configPc cfg).toNat} {formatRegs (Runner.configRegs cfg)}"

def transitionName (t : SymbolicTransition Status Γ) : String :=
  s!"{statusName t.src}->{match t.tgt with | some tgt => statusName tgt | none => statusName t.src}"

def runLoopIO (trace : Bool) : Nat → Nat → Config Status Γ → IO RunOutcome
  | fuel, steps, cfg => do
      match Runner.step cfg with
      | .terminalHalted => pure (.halted steps cfg)
      | .terminalStuck reason => pure (.stuck reason steps cfg)
      | .noEnabled => pure (.noEnabled steps cfg)
      | .ambiguous enabled => pure (.ambiguous steps enabled cfg)
      | .stepped t next =>
          match fuel with
          | 0 => pure (.fuelExhausted steps cfg)
          | fuel' + 1 =>
              if trace then
                IO.println s!"step={steps} {transitionName t}"
                IO.println s!"  before {formatConfig cfg}"
                IO.println s!"  after  {formatConfig next}"
              runLoopIO trace fuel' (steps + 1) next

def runLoadedIO (trace : Bool) (loaded : LoadedProgram) (maxSteps : Nat) : IO RunOutcome :=
  runLoopIO trace maxSteps 0 loaded.config

def outcomeExitCode : RunOutcome → UInt32
  | .halted .. => 0
  | _ => 1

def printOutcome : RunOutcome → IO Unit
  | .halted steps final => IO.println s!"halted steps={steps} {formatConfig final}"
  | .stuck reason steps final => IO.println s!"stuck({repr reason}) steps={steps} {formatConfig final}"
  | .fuelExhausted steps final => IO.println s!"fuel-exhausted steps={steps} {formatConfig final}"
  | .noEnabled steps final => IO.println s!"internal-no-enabled steps={steps} {formatConfig final}"
  | .ambiguous steps enabled final =>
      IO.println s!"internal-ambiguous steps={steps} enabled={enabled.length} {formatConfig final}"
  | .loadError (.asm err) => IO.eprintln s!"parse-error: {repr err}"
  | .loadError (.loader err) => IO.eprintln s!"load-error: {repr err}"

def runParsed (opts : RunOptions) : IO RunOutcome := do
  match opts.rawBytes? with
  | some bytes =>
      match loadBytes bytes opts.load with
      | .error err => pure (.loadError (.loader err))
      | .ok loaded => runLoadedIO opts.trace loaded opts.maxSteps
  | none =>
      match opts.program? with
      | none => pure (.loadError (.asm (.emptyInput)))
      | some path =>
          let source ← IO.FS.readFile path
          match Asm.assembleProgram source with
          | .error err => pure (.loadError (.asm err))
          | .ok bytes =>
              match loadBytes bytes opts.load with
              | .error err => pure (.loadError (.loader err))
              | .ok loaded => runLoadedIO opts.trace loaded opts.maxSteps

def helpText : String :=
  String.intercalate "\n"
    [ "Programmable TinyMemory CLI over the committed programmable STS."
    , ""
    , "Bazel usage:"
    , "  nix develop --command scripts/bazelw run //:target__ghot__ghot -- tinymemory PROGRAM [options]"
    , "  nix develop --command scripts/bazelw run //:target__ghot__ghot -- tinymemory --raw-hex BYTES [options]"
    , "  nix develop --command scripts/bazelw run //:target__ghot__ghot -- tinymemory help"
    , ""
    , "Lake fallback:"
    , "  lake exe ghot -- tinymemory PROGRAM [options]"
    , "  lake exe ghot -- tinymemory --raw-hex BYTES [options]"
    , "  lake exe ghot -- tinymemory help"
    , ""
    , "Options:"
    , "  --max-steps N"
    , "  --trace"
    , "  --base N"
    , "  --entry N"
    , "  --reg xN=N"
    , "  --mem ADDR=BYTE"
    , "  --allow-code-data-overlap"
    , "  --raw-hex BYTES      comma- or space-separated bytes, e.g. '0x00,0,0,0'"
    , ""
    , "Results distinguish: halted, stuck(reason), fuel-exhausted, parse-error,"
    , "load-error, internal-no-enabled, internal-ambiguous."
    ]

def runCommand (args : List String) : IO UInt32 := do
  match parseCommandArgs args with
  | .error msg =>
      IO.eprintln s!"parse-error: {msg}"
      IO.eprintln helpText
      pure 2
  | .ok opts =>
      let outcome ← runParsed opts
      printOutcome outcome
      pure (outcomeExitCode outcome)

def main : List String → IO UInt32
  | [] => IO.println helpText *> pure 0
  | "help" :: _ => IO.println helpText *> pure 0
  | args => runCommand args

end CLI
end Programmable
end TinyMemory
end Examples

end QfAbv
end LTS
end Ghot
