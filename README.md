# tmvm

TinyMemory Rust emulator and Lean semantics, assembler, loaders, and runners.
This mainline retains the ordinary VM and its proofs, including the Rust/Lean
correspondence tests. The self-hosting proof tree, certificate generators, proof
checks, and dedicated CI job have been removed. The raw assembly example at
`fixtures/tinymemory/selfhost/interp-step.tm` is retained as source material;
the former self-hosting proof and executable-check targets are not included.

Enter `nix develop` once, then run commands directly in that shell:

- `lake build`: build the complete remaining Lean module closure.
- `cargo test --locked --lib`: run the Rust emulator tests.
- `cargo build --locked --all-targets`: build the Rust targets.
- `lake build tinymemory-bounded-oracle`, then
  `TINYMORY_LEAN_ORACLE="$PWD/.lake/build/bin/tinymemory-bounded-oracle" cargo test --locked --test oracle_roundtrip`:
  run the Rust/Lean correspondence tests.

Source paths and namespaces are preserved. Lean uses bundled Init/Std; there are
no external Lake packages. Standalone validation uses Lake/Cargo; the copied
Rust Bazel declarations are not a configured standalone Bazel workspace.

## Provenance

Selected from the archived `heartpunk/tmvm` mainline at
`c78b76115b3cdb294eb68bddd78c184722ae9f7b`, recovered from
`heartpunk-xybs-dependency-backup-2026-10-13/tmvm.tar.zst`.
`export-sources.json` retains the original Ghot revision and source hashes for
the files kept from that export. The old repository and archive remain intact.
