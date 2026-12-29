#!/usr/bin/env bash
set -euo pipefail

lake build tinymemory-bounded-oracle

# A bad request or truncated state must not break the next request.
actual=$(.lake/build/bin/tinymemory-bounded-oracle --oracle <<'REQUESTS'
UNKNOWN
STEP 1 0 0
PING 2 42
QUIT
PING 3 99
REQUESTS
)
diff -u - <(printf '%s\n' "$actual") <<'EXPECTED'
ERR malformed-request
ERR 1 invalid-state-width
PONG 2 42
BYE
EXPECTED
