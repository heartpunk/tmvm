import Lake
open Lake DSL
package tmvm where
  version := v!"0.1.0"
@[default_target] lean_lib Ghot where
  globs := #[`Ghot.+]
lean_exe «tinymemory-bounded-oracle» where
  root := `Ghot.LTS.QfAbv.Examples.TinyMemory.Programmable.BoundedOracleMain
