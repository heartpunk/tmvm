import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Loader.Correctness.Core
import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.Asm.Correctness.ISA
import Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.RunnerFast

namespace Ghot
namespace LTS
namespace QfAbv
namespace Examples
namespace TinyMemory
namespace Programmable
namespace Loader
namespace Correctness

open Encoding

private theorem bytesAt_of_getElem?_eq_some {mem : Mem} {base : Addr}
    {bytes : List Byte} {offset : Nat} {value : Byte}
    (hbytes : BytesAt mem base bytes)
    (hget : bytes[offset]? = some value) :
    mem (byteAddr base offset) = value := by
  have hi : offset < bytes.length := by
    by_cases hi : offset < bytes.length
    · exact hi
    · simp [hi] at hget
  calc
    mem (byteAddr base offset) = bytes.get ⟨offset, hi⟩ := hbytes offset hi
    _ = value := by
      simpa [List.getElem?_eq_getElem hi] using hget

theorem bytesAt_instructionAt {mem : Mem} {base : Addr} {bytes : List Byte}
    {offset : Nat} {instr : Encoding.InstrBytes}
    (hbytes : BytesAt mem base bytes)
    (hlookup : Encoding.Program.instructionAt bytes offset = some instr) :
    ({ op := mem (byteAddr base offset)
       a := mem (byteAddr base (offset + 1))
       b := mem (byteAddr base (offset + 2))
       c := mem (byteAddr base (offset + 3)) } : Encoding.InstrBytes) = instr := by
  have facts := Encoding.Program.instructionAt_facts hlookup
  have hop := bytesAt_of_getElem?_eq_some hbytes facts.op
  have ha := bytesAt_of_getElem?_eq_some hbytes facts.a
  have hb := bytesAt_of_getElem?_eq_some hbytes facts.b
  have hc := bytesAt_of_getElem?_eq_some hbytes facts.c
  cases instr
  cases hop
  cases ha
  cases hb
  cases hc
  rfl

theorem bytesAt_concrete_instrBytes {s : Concrete.State} {base : Addr}
    {bytes : List Byte} {offset : Nat} {instr : Encoding.InstrBytes}
    (hbytes : BytesAt s.mem base bytes)
    (hpc : s.pc = byteAddr base offset)
    (hlookup : Encoding.Program.instructionAt bytes offset = some instr) :
    Concrete.instrBytes s = instr := by
  change
    ({ op := s.mem (pcFieldAddr s.pc 0)
       a := s.mem (pcFieldAddr s.pc 1)
       b := s.mem (pcFieldAddr s.pc 2)
       c := s.mem (pcFieldAddr s.pc 3) } : Encoding.InstrBytes) = instr
  rw [hpc]
  simpa [pcFieldAddr, byteAddr, BitVec.ofNat_add, BitVec.add_assoc] using
    bytesAt_instructionAt hbytes hlookup

theorem imageBytesAt_instruction_step_to_C
    {program : List Encoding.PrimitiveInstruction} {bytes : List Byte}
    {base : Addr} (image : Encoding.Program.Image program bytes)
    (i : Nat) (hi : i < program.length) (s : Concrete.State)
    (hbytes : BytesAt s.mem base bytes)
    (hpc : s.pc = byteAddr base (4 * i))
    (hRunning : s.status = Status.running)
    (hAligned : pcAligned s.pc = true) :
    exists t tr,
      Concrete.step s = some t /\
      C.toLTS.Tr (Concrete.toConfig s) tr (Concrete.toConfig t) := by
  have hInstr : Concrete.instrBytes s =
      Encoding.encodePrimitive (program.get ⟨i, hi⟩) :=
    bytesAt_concrete_instrBytes hbytes hpc (image.instructionAt i hi)
  exact Asm.Correctness.encodedPrimitive_step_to_C
    (program.get ⟨i, hi⟩) s hRunning hAligned hInstr

/-- Successful assembly and loading expose both the independent source witness
and the exact pointwise memory image. -/
inductive LoadedAssemblyWitness (source : String) (bytes : List Byte)
    (opts : LoadOptions) (loaded : LoadedProgram) : Prop where
  | intro {program : List Encoding.PrimitiveInstruction}
      (sourceDenotes : Asm.Spec.SourceProgramDenotes source program)
      (parsed : Asm.parseProgram source = .ok program)
      (image : Encoding.Program.Image program bytes)
      (loadedBytes : BytesAt loaded.mem opts.base bytes) :
      LoadedAssemblyWitness source bytes opts loaded

theorem assemble_load_sound {source : String} {bytes : List Byte}
    {opts : LoadOptions} {loaded : LoadedProgram}
    (hassemble : Asm.assembleProgram source = .ok bytes)
    (hload : loadBytes bytes opts = .ok loaded)
    (hinjective : CodeAddressesInjective opts.base bytes.length)
    (hpreserved : CodeBytesPreserved bytes opts) :
    LoadedAssemblyWitness source bytes opts loaded := by
  cases Asm.Correctness.assembleProgram_sound hassemble with
  | intro sourceDenotes parsed image =>
      exact .intro sourceDenotes parsed image
        (loadBytes_bytesAt hload hinjective hpreserved)

theorem loadedProgram_instruction_step_to_C
    {program : List Encoding.PrimitiveInstruction} {bytes : List Byte}
    {opts : LoadOptions} {loaded : LoadedProgram}
    (image : Encoding.Program.Image program bytes)
    (hload : loadBytes bytes opts = .ok loaded)
    (hinjective : CodeAddressesInjective opts.base bytes.length)
    (hpreserved : CodeBytesPreserved bytes opts)
    (i : Nat) (hi : i < program.length) (s : Concrete.State)
    (hmem : s.mem = loaded.mem)
    (hpc : s.pc = byteAddr opts.base (4 * i))
    (hRunning : s.status = Status.running)
    (hAligned : pcAligned s.pc = true) :
    exists t tr,
      Concrete.step s = some t /\
      C.toLTS.Tr (Concrete.toConfig s) tr (Concrete.toConfig t) := by
  have hloaded := loadBytes_bytesAt hload hinjective hpreserved
  have hsbytes : BytesAt s.mem opts.base bytes := by
    simpa [hmem] using hloaded
  exact imageBytesAt_instruction_step_to_C image i hi s hsbytes hpc
    hRunning hAligned

theorem assembled_loaded_instruction_step_to_C
    {source : String} {program : List Encoding.PrimitiveInstruction}
    {bytes : List Byte} {opts : LoadOptions} {loaded : LoadedProgram}
    (hassemble : Asm.assembleProgram source = .ok bytes)
    (hparsed : Asm.parseProgram source = .ok program)
    (hload : loadBytes bytes opts = .ok loaded)
    (hinjective : CodeAddressesInjective opts.base bytes.length)
    (hpreserved : CodeBytesPreserved bytes opts)
    (i : Nat) (hi : i < program.length) (s : Concrete.State)
    (hmem : s.mem = loaded.mem)
    (hpc : s.pc = byteAddr opts.base (4 * i))
    (hRunning : s.status = Status.running)
    (hAligned : pcAligned s.pc = true) :
    exists t tr,
      Concrete.step s = some t /\
      C.toLTS.Tr (Concrete.toConfig s) tr (Concrete.toConfig t) := by
  cases Asm.Correctness.assembleProgram_sound hassemble with
  | intro sourceDenotes parsed image =>
      have hprogram : _ = program := Except.ok.inj (parsed.symm.trans hparsed)
      subst program
      exact loadedProgram_instruction_step_to_C image hload hinjective hpreserved
        i hi s hmem hpc hRunning hAligned

theorem fastLoadBytes_mem {bytes : List Byte} {opts : LoadOptions}
    {loaded : RunnerFast.LoaderFast.LoadedProgram}
    (hload : RunnerFast.LoaderFast.loadBytes bytes opts = .ok loaded) :
    _root_.Ghot.QfAbv.Fast.FastVal.denote loaded.mem =
      applyDataOverrides (writeBytes zeroMem opts.base bytes 0) opts.data := by
  unfold RunnerFast.LoaderFast.loadBytes at hload
  by_cases hmisaligned : pcAligned opts.entry = false
  · simp [hmisaligned] at hload
  · simp only [hmisaligned] at hload
    cases hoverlap : firstOverlap? (codeAddresses opts.base bytes.length) opts.data with
    | none =>
        simp [hoverlap] at hload
        subst loaded
        change _root_.Ghot.QfAbv.Fast.FastVal.denote
            (RunnerFast.LoaderFast.applyDataOverridesVal
              (RunnerFast.LoaderFast.writeBytesVal
                RunnerFast.LoaderFast.zeroMemVal opts.base bytes 0) opts.data) = _
        rw [RunnerFast.LoaderFast.applyDataOverridesVal_denote]
        rw [RunnerFast.LoaderFast.writeBytesVal_denote]
        rw [RunnerFast.LoaderFast.zeroMemVal_denote]
    | some addr =>
        by_cases hallow : opts.allowCodeDataOverlap = true
        · simp [hoverlap, hallow] at hload
          subst loaded
          change _root_.Ghot.QfAbv.Fast.FastVal.denote
              (RunnerFast.LoaderFast.applyDataOverridesVal
                (RunnerFast.LoaderFast.writeBytesVal
                  RunnerFast.LoaderFast.zeroMemVal opts.base bytes 0) opts.data) = _
          rw [RunnerFast.LoaderFast.applyDataOverridesVal_denote]
          rw [RunnerFast.LoaderFast.writeBytesVal_denote]
          rw [RunnerFast.LoaderFast.zeroMemVal_denote]
        · simp [hoverlap, hallow] at hload

theorem fastLoadBytes_bytesAt {bytes : List Byte} {opts : LoadOptions}
    {loaded : RunnerFast.LoaderFast.LoadedProgram}
    (hload : RunnerFast.LoaderFast.loadBytes bytes opts = .ok loaded)
    (hinjective : CodeAddressesInjective opts.base bytes.length)
    (hpreserved : CodeBytesPreserved bytes opts) :
    BytesAt (_root_.Ghot.QfAbv.Fast.FastVal.denote loaded.mem)
      opts.base bytes := by
  rw [fastLoadBytes_mem hload]
  exact applyDataOverrides_preserves_bytesAt
    (writeBytes_bytesAt hinjective) hpreserved

theorem fastLoadedProgram_instruction_step_to_C
    {program : List Encoding.PrimitiveInstruction} {bytes : List Byte}
    {opts : LoadOptions} {loaded : RunnerFast.LoaderFast.LoadedProgram}
    (image : Encoding.Program.Image program bytes)
    (hload : RunnerFast.LoaderFast.loadBytes bytes opts = .ok loaded)
    (hinjective : CodeAddressesInjective opts.base bytes.length)
    (hpreserved : CodeBytesPreserved bytes opts)
    (i : Nat) (hi : i < program.length) (s : Concrete.State)
    (hmem : s.mem = _root_.Ghot.QfAbv.Fast.FastVal.denote loaded.mem)
    (hpc : s.pc = byteAddr opts.base (4 * i))
    (hRunning : s.status = Status.running)
    (hAligned : pcAligned s.pc = true) :
    exists t tr,
      Concrete.step s = some t /\
      C.toLTS.Tr (Concrete.toConfig s) tr (Concrete.toConfig t) := by
  have hloaded := fastLoadBytes_bytesAt hload hinjective hpreserved
  have hsbytes : BytesAt s.mem opts.base bytes := by
    simpa [hmem] using hloaded
  exact imageBytesAt_instruction_step_to_C image i hi s hsbytes hpc
    hRunning hAligned

end Correctness
end Loader
end Programmable
end TinyMemory
end Examples
end QfAbv
end LTS
end Ghot
