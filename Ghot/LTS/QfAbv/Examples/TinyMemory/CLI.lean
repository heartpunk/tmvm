import Ghot.LTS.QfAbv.Examples.TinyMemory

/-!
Historical concrete runner for the older fixed TinyMemory example.

This module is retained only as reference material for the fixed five-site
example in `Ghot.LTS.QfAbv.Examples.TinyMemory`. It is not imported by the
aggregate examples module, not wired into the executable, and is not the current
TinyMemory authority. Use `Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable` and
`...Programmable.CLI` for the active programmable machine.
-/

namespace Ghot
namespace LTS
namespace QfAbv

open _root_.Ghot.QfAbv

namespace Examples
namespace TinyMemory
namespace CLI

def Site.toName : Site → String
  | .load => "load"
  | .branch => "branch"
  | .add => "add"
  | .store => "store"
  | .halt => "halt"

def Site.ofName? : String → Option Site
  | "load" => some .load
  | "branch" => some .branch
  | "add" => some .add
  | "store" => some .store
  | "halt" => some .halt
  | _ => none

def formatWord (w : Word) : String := toString w.toNat

def formatAddr (a : Addr) : String := toString a.toNat

def memAt (m : Mem) (addr : Nat) : Word :=
  m (BitVec.ofNat addrWidth addr)

def nonzeroMemEntries (m : Mem) : List (Nat × Nat) :=
  (List.range (Nat.pow 2 addrWidth)).filterMap fun addr =>
    let value := (memAt m addr).toNat
    if value = 0 then none else some (addr, value)

def formatMemEntries : List (Nat × Nat) → String
  | [] => "{}"
  | entries =>
      "{" ++ String.intercalate ", "
        (entries.map (fun (addr, value) => s!"{addr}:{value}")) ++ "}"

def readR0 (cfg : Config Site Γ) : Word := Env.lookup cfg.env r0Var

def readR1 (cfg : Config Site Γ) : Addr := Env.lookup cfg.env r1Var

def readMem (cfg : Config Site Γ) : Mem := Env.lookup cfg.env memVar

def formatConfig (cfg : Config Site Γ) : String :=
  s!"control={Site.toName cfg.control} r0={formatWord (readR0 cfg)} " ++
  s!"r1={formatAddr (readR1 cfg)} mem={formatMemEntries (nonzeroMemEntries (readMem cfg))}"

def transitionName (t : SymbolicTransition Site Γ) : String :=
  s!"{Site.toName t.src}->{match t.tgt with | some tgt => Site.toName tgt | none => Site.toName t.src}"

inductive StepResult where
  | halted
  | stuck (candidates : List (SymbolicTransition Site Γ))
  | ambiguous (enabled : List (SymbolicTransition Site Γ))
  | stepped (transition : SymbolicTransition Site Γ) (next : Config Site Γ)

def enabledTransitions (cfg : Config Site Γ) : List (SymbolicTransition Site Γ) :=
  (C.transAt cfg.control).filter fun t => Eval.evalBool cfg.env t.label.guard

/-- One concrete step of the committed TinyMemory transition system. -/
def step (cfg : Config Site Γ) : StepResult :=
  let candidates := C.transAt cfg.control
  let enabled := enabledTransitions cfg
  match enabled with
  | [] =>
      if candidates.isEmpty then .halted else .stuck candidates
  | [t] => .stepped t (t.nextConfig cfg)
  | _ => .ambiguous enabled

structure RunOutcome where
  status : String
  steps : Nat
  final : Config Site Γ

def runLoop (trace : Bool) : Nat → Nat → Config Site Γ → IO RunOutcome
  | fuel, steps, cfg => do
      match step cfg with
      | .halted => pure { status := "halted", steps := steps, final := cfg }
      | .stuck candidates =>
          if trace then
            IO.println s!"stuck at step={steps} {formatConfig cfg} candidates={candidates.length}"
          pure { status := "stuck", steps := steps, final := cfg }
      | .ambiguous enabled =>
          if trace then
            IO.println s!"ambiguous at step={steps} {formatConfig cfg} enabled={enabled.map transitionName}"
          pure { status := "ambiguous", steps := steps, final := cfg }
      | .stepped t next =>
          match fuel with
          | 0 => pure { status := "max-steps", steps := steps, final := cfg }
          | fuel' + 1 =>
              if trace then
                IO.println s!"step={steps} {transitionName t}"
                IO.println s!"  before {formatConfig cfg}"
                IO.println s!"  after  {formatConfig next}"
              runLoop trace fuel' (steps + 1) next

def applyOverrides (overrides : List (Addr × Word)) : Mem :=
  overrides.foldl (fun m (addr, value) => Eval.memStore m addr value) zeroMem

structure RunOptions where
  start : Site := .load
  r0 : Word := 0#8
  r1 : Addr := 3#4
  overrides : List (Addr × Word) := []
  maxSteps : Nat := 16
  trace : Bool := false

def initialConfig (opts : RunOptions) : Config Site Γ :=
  configAt opts.start opts.r0 opts.r1 (applyOverrides opts.overrides)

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

def parseWord (what s : String) : Except String Word := do
  let n ← parseNat what s
  pure (BitVec.ofNat wordWidth n)

def parseAddr (what s : String) : Except String Addr := do
  let n ← parseNat what s
  pure (BitVec.ofNat addrWidth n)

def parseMemOverride (s : String) : Except String (Addr × Word) :=
  match s.splitOn "=" with
  | [addr, value] => do
      let a ← parseAddr "memory address" addr
      let v ← parseWord "memory value" value
      pure (a, v)
  | _ => .error s!"memory override must be ADDR=VALUE, got: {s}"

def helpText : String :=
  String.intercalate "\n"
    [ "Historical fixed TinyMemory CLI (not the programmable TinyMemory authority)."
    , ""
    , "Usage:"
    , "  lake exe ghot -- tinymemory run [options]"
    , "  lake exe ghot -- tinymemory fixtures"
    , "  lake exe ghot -- tinymemory help"
    , ""
    , "Run options:"
    , "  --start SITE       start control site: load, branch, add, store, halt (default: load)"
    , "  --r0 N            initial r0 byte, decimal or 0x-prefixed hex (default: 0)"
    , "  --r1 N            initial r1 4-bit address, decimal or 0x-prefixed hex (default: 3)"
    , "  --mem A=V         set memory address A to byte V; may be repeated"
    , "  --max-steps N     maximum concrete steps before stopping (default: 16)"
    , "  --trace           print per-step trace"
    , ""
    , "Examples:"
    , "  lake exe ghot -- tinymemory run --mem 3=41 --trace"
    , "  lake exe ghot -- tinymemory run --r1 2 --mem 2=7 --mem 3=9"
    , "  lake exe ghot -- tinymemory fixtures"
    ]

def parseRunArgs : List String → RunOptions → Except String RunOptions
  | [], opts => .ok opts
  | "--trace" :: rest, opts => parseRunArgs rest { opts with trace := true }
  | "--start" :: site :: rest, opts =>
      match Site.ofName? site with
      | some start => parseRunArgs rest { opts with start := start }
      | none => .error s!"unknown start site: {site}"
  | "--r0" :: value :: rest, opts => do
      let r0 ← parseWord "r0" value
      parseRunArgs rest { opts with r0 := r0 }
  | "--r1" :: value :: rest, opts => do
      let r1 ← parseAddr "r1" value
      parseRunArgs rest { opts with r1 := r1 }
  | "--mem" :: spec :: rest, opts => do
      let entry ← parseMemOverride spec
      parseRunArgs rest { opts with overrides := opts.overrides ++ [entry] }
  | "--max-steps" :: value :: rest, opts => do
      let maxSteps ← parseNat "max steps" value
      parseRunArgs rest { opts with maxSteps := maxSteps }
  | flag :: _, _ => .error s!"unknown or incomplete run option: {flag}"

def runCommand (args : List String) : IO UInt32 := do
  match parseRunArgs args {} with
  | .error msg =>
      IO.eprintln s!"error: {msg}"
      IO.eprintln helpText
      pure 2
  | .ok opts =>
      let cfg := initialConfig opts
      if opts.trace then
        IO.println s!"initial {formatConfig cfg}"
      let outcome ← runLoop opts.trace opts.maxSteps 0 cfg
      IO.println s!"status={outcome.status} steps={outcome.steps} {formatConfig outcome.final}"
      pure (if outcome.status = "halted" then 0 else 1)

structure Fixture where
  name : String
  opts : RunOptions
  expectedSteps : Nat
  expectedR0 : Nat
  expectedR1 : Nat
  expectedMem : List (Nat × Nat)

def Fixture.expectedConfigSummary (fixture : Fixture) : String :=
  s!"steps={fixture.expectedSteps} r0={fixture.expectedR0} r1={fixture.expectedR1} " ++
  s!"mem={formatMemEntries fixture.expectedMem}"

def fixtures : List Fixture :=
  [ { name := "zero-load"
      opts := { r1 := 3#4, overrides := [] }
      expectedSteps := 2
      expectedR0 := 0
      expectedR1 := 3
      expectedMem := [] }
  , { name := "nonzero-load-store"
      opts := { r1 := 3#4, overrides := [(3#4, 41#8)] }
      expectedSteps := 4
      expectedR0 := 42
      expectedR1 := 3
      expectedMem := [(3, 42)] }
  , { name := "wraparound-store"
      opts := { r1 := 3#4, overrides := [(3#4, 255#8)] }
      expectedSteps := 4
      expectedR0 := 0
      expectedR1 := 3
      expectedMem := [] }
  , { name := "address-variation"
      opts := { r1 := 2#4, overrides := [(2#4, 7#8), (3#4, 9#8)] }
      expectedSteps := 4
      expectedR0 := 8
      expectedR1 := 2
      expectedMem := [(2, 8), (3, 9)] }
  , { name := "load-overwrites-r0"
      opts := { r0 := 99#8, r1 := 3#4, overrides := [] }
      expectedSteps := 2
      expectedR0 := 0
      expectedR1 := 3
      expectedMem := [] }
  , { name := "start-halt"
      opts := { start := .halt, r0 := 17#8, r1 := 4#4, overrides := [(4#4, 88#8)] }
      expectedSteps := 0
      expectedR0 := 17
      expectedR1 := 4
      expectedMem := [(4, 88)] }
  , { name := "start-branch-zero"
      opts := { start := .branch, r0 := 0#8, r1 := 5#4, overrides := [(5#4, 12#8)] }
      expectedSteps := 1
      expectedR0 := 0
      expectedR1 := 5
      expectedMem := [(5, 12)] }
  , { name := "start-branch-nonzero"
      opts := { start := .branch, r0 := 7#8, r1 := 5#4, overrides := [(5#4, 12#8)] }
      expectedSteps := 3
      expectedR0 := 8
      expectedR1 := 5
      expectedMem := [(5, 8)] }
  ]

def checkFixture (fixture : Fixture) : IO Bool := do
  let outcome ← runLoop false fixture.opts.maxSteps 0 (initialConfig fixture.opts)
  let gotMem := nonzeroMemEntries (readMem outcome.final)
  let ok := outcome.status = "halted"
    && outcome.steps = fixture.expectedSteps
    && (readR0 outcome.final).toNat = fixture.expectedR0
    && (readR1 outcome.final).toNat = fixture.expectedR1
    && gotMem = fixture.expectedMem
  if ok then
    IO.println s!"PASS {fixture.name}"
  else
    IO.println s!"FAIL {fixture.name}"
    IO.println s!"  expected {fixture.expectedConfigSummary}"
    IO.println (s!"  got status={outcome.status} steps={outcome.steps} " ++
      s!"r0={(readR0 outcome.final).toNat} r1={(readR1 outcome.final).toNat} " ++
      s!"mem={formatMemEntries gotMem}")
  pure ok

def fixturesCommand : IO UInt32 := do
  let results ← fixtures.mapM checkFixture
  let failed := (results.filter fun ok => !ok).length
  if failed = 0 then
    IO.println s!"all {results.length} TinyMemory fixtures passed"
    pure 0
  else
    IO.eprintln s!"{failed}/{results.length} TinyMemory fixtures failed"
    pure 1

def main : List String → IO UInt32
  | [] => IO.println helpText *> pure 0
  | "help" :: _ => IO.println helpText *> pure 0
  | "run" :: args => runCommand args
  | "fixtures" :: _ => fixturesCommand
  | cmd :: _ => do
      IO.eprintln s!"unknown TinyMemory command: {cmd}"
      IO.eprintln helpText
      pure 2

end CLI
end TinyMemory
end Examples
end QfAbv
end LTS
end Ghot
