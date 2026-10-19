# Working boundary
- Edit sources locally; transfer snapshots to Abraxas for execution.
- Execute commands in one persistent Nix development shell within a detached user-systemd cgroup. Restart and verify it if lost; do not activate Nix separately for each command.
- Use JJ. Push through `jj git push` using the user-authorized heartpunk SSH identity. Keep gh CLI authenticated as heartpunk-helper-bot. Never merge.
- Inference inputs are independent concrete binary execution traces. Trusted primitive operations provide their semantics. Symbolic candidates are outputs; canonical VM semantics are a separate verification target.
- The user directs the Lean port of the Python algorithm closely. Ask before substantive scope, semantics or proof-assumption decisions.
