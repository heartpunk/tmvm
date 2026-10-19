import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable

/-!
Loader for programmable TinyMemory.

The loader places assembled or raw bytes into the programmable TinyMemory memory
model and constructs an initial configuration. It does not execute instructions
or define instruction semantics.
-/

namespace Ghot
namespace LTS
namespace QfAbv

open _root_.Ghot.QfAbv

namespace Examples
namespace TinyMemory
namespace Programmable
namespace Loader

/-- Explicit byte override in the unified byte-addressed memory. -/
structure DataOverride where
  addr : Addr
  value : Byte
  deriving DecidableEq, Repr

/-- Explicit register override for initial configurations. Writes to `x0` use
`writeReg`, so the architectural hardwired-zero behavior is preserved. -/
structure RegOverride where
  reg : RegIndex
  value : Word
  deriving DecidableEq, Repr

/-- Loader options for assembled or raw byte programs. -/
structure LoadOptions where
  base : Addr := 0#32
  entry? : Option Addr := none
  data : List DataOverride := []
  regs : List RegOverride := []
  allowCodeDataOverlap : Bool := false
  deriving DecidableEq, Repr

/-- Concrete loaded program state before execution. -/
structure LoadedProgram where
  entry : Addr
  regs : Regs
  mem : Mem
  programByteCount : Nat

inductive LoaderError where
  | misalignedEntry (entry : Addr)
  | codeDataOverlap (addr : Addr)
  deriving DecidableEq, Repr

def byteAddr (base : Addr) (offset : Nat) : Addr :=
  base + BitVec.ofNat addrWidth offset

def codeAddresses (base : Addr) : Nat → List Addr
  | 0 => []
  | n + 1 => codeAddresses base n ++ [byteAddr base n]

def addrIn (addr : Addr) : List Addr → Bool
  | [] => false
  | x :: xs => if x = addr then true else addrIn addr xs

def firstOverlap? (code : List Addr) : List DataOverride → Option Addr
  | [] => none
  | d :: rest => if addrIn d.addr code then some d.addr else firstOverlap? code rest

def writeBytes (mem : Mem) (base : Addr) : List Byte → Nat → Mem
  | [], _ => mem
  | byte :: rest, offset =>
      let mem' := Eval.memStore mem (byteAddr base offset) byte
      writeBytes mem' base rest (offset + 1)

def applyDataOverrides (mem : Mem) (data : List DataOverride) : Mem :=
  data.foldl (fun m d => Eval.memStore m d.addr d.value) mem

def applyRegOverrides (regs : Regs) (overrides : List RegOverride) : Regs :=
  overrides.foldl (fun rs r => writeReg rs r.reg r.value) regs

/-- Effective entry point: explicit entry wins, otherwise execution starts at
the load base. -/
def LoadOptions.entry (opts : LoadOptions) : Addr :=
  opts.entry?.getD opts.base

/-- Load raw bytes into memory and prepare initial registers. Data overrides are
applied after code bytes; overlap is rejected unless explicitly allowed. -/
def loadBytes (bytes : List Byte) (opts : LoadOptions := {}) : Except LoaderError LoadedProgram := do
  let entry := opts.entry
  if !pcAligned entry then
    .error (.misalignedEntry entry)
  else
    let code := codeAddresses opts.base bytes.length
    match firstOverlap? code opts.data with
    | some addr =>
        if opts.allowCodeDataOverlap then
          let mem := applyDataOverrides (writeBytes zeroMem opts.base bytes 0) opts.data
          let regs := applyRegOverrides zeroRegs opts.regs
          .ok { entry := entry, regs := regs, mem := mem, programByteCount := bytes.length }
        else
          .error (.codeDataOverlap addr)
    | none =>
        let mem := applyDataOverrides (writeBytes zeroMem opts.base bytes 0) opts.data
        let regs := applyRegOverrides zeroRegs opts.regs
        .ok { entry := entry, regs := regs, mem := mem, programByteCount := bytes.length }

def LoadedProgram.config (program : LoadedProgram) : Config Status Γ :=
  configAt .running program.entry program.regs program.mem

def loadBytesOkAt (addr : Addr) (expected : Byte)
    (result : Except LoaderError LoadedProgram) : Bool :=
  match result with
  | .ok loaded => loaded.mem addr = expected
  | .error _ => false

def loadBytesErrorEq (actual expected : Except LoaderError LoadedProgram) : Bool :=
  match actual, expected with
  | .error a, .error b => decide (a = b)
  | _, _ => false

example : loadBytesOkAt 0#32 0x01#8 (loadBytes [0x01#8, 0x02#8]) = true := by
  native_decide

example : loadBytesOkAt 1#32 0x02#8 (loadBytes [0x01#8, 0x02#8]) = true := by
  native_decide

example : loadBytesErrorEq
    (loadBytes [0x00#8] { data := [{ addr := 0#32, value := 0xff#8 }] })
    (.error (.codeDataOverlap 0#32)) = true := by
  native_decide

example : loadBytesOkAt 0#32 0xff#8
    (loadBytes [0x00#8]
      { data := [{ addr := 0#32, value := 0xff#8 }], allowCodeDataOverlap := true }) = true := by
  native_decide

example : loadBytesErrorEq (loadBytes [0x00#8] { entry? := some 2#32 })
    (.error (.misalignedEntry 2#32)) = true := by
  native_decide

example :
    (
    match loadBytes [0x00#8] { base := 4#32 } with
    | .ok loaded => decide (loaded.entry = 4#32)
    | .error _ => false) = true := by
  native_decide

example :
    (
    match loadBytes [0x00#8] { base := 4#32, entry? := some 8#32 } with
    | .ok loaded => decide (loaded.entry = 8#32)
    | .error _ => false) = true := by
  native_decide

example :
    (
    match loadBytes [] { regs := [{ reg := 1#3, value := 42#32 }] } with
    | .ok loaded => decide (readReg loaded.regs 1#3 = 42#32)
    | .error _ => false) = true := by
  native_decide

example :
    (
    match loadBytes [] { regs := [{ reg := x0, value := 42#32 }] } with
    | .ok loaded => decide (readReg loaded.regs x0 = 0#32)
    | .error _ => false) = true := by
  native_decide

end Loader
end Programmable
end TinyMemory
end Examples

end QfAbv
end LTS
end Ghot
