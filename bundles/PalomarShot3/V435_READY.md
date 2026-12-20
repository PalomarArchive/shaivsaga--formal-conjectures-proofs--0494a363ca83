# PalomarShot3 v4.35.0 verification

**STAGED_PENDING_AZURE**

The Game 7 inputs match the v4.34.1 modular closure hashes, and the W₅ inputs match the three v4.34.1 grader receipts. The Anick source matches the isolated v4.35.0 build and standard-axiom report. The earlier concatenated Game 7 grading attempt failed. This project keeps the verified module boundaries.

The byte-for-byte inputs are under `source-inputs/` with hashes in `source-inputs.json`. The Lake packaging qualifies local imports and adds module headers. The W₅ source shares the identical edge-count definitions from FractionalRounding. The Challenge and Solution declare the target signatures in separate environments and use the shared proof implementations under suffixed names. The Fröberg reference signature comes from the standalone Challenge, and its instances and definitions come from the standalone solution. Both sides require built proofs to satisfy the zero-placeholder rule. The resulting comparison checks the staged signatures and submits the shared proof implementations to the three kernels.

Run the following on the verification host from the proofs repository root. Use a fresh checkout with the v4.35.0 toolchain and the `con-ron` and `nanoda_bin` executables on PATH. If using Azure, validate the off-host Conjection checkout's origin first and update it to `https://github.com/shaivsaga/conjection-core.git` if it still points to `shaivsaga/conjection`.

```bash
set -euo pipefail
cd bundles/PalomarShot3
receipt_dir="$(mktemp -d)/palomarshot3-v435"
timeout 3600 python3 verify-v435.py "$receipt_dir"
cat "$receipt_dir/receipt.json"
```

Collect the receipt directory, including logs, even if the command fails. The JSON records the checkout SHA, command exit codes, exact per-declaration `pp.all` SHA-256 values for both sides, and transitive axiom reports. Require `PASS` from the receipt before marking v4.35.0 verified. On Azure, collect the receipts and immediately deallocate `conjection-vm`, including on failure, then confirm `PowerState/deallocated`.

`Green56_U3CharTwo` is **SOLO_RECOMMENDED**.

The monorepo's legacy static validator requires Mathlib-only Challenge imports. This bundle imports the proof modules so that its Challenge can be built without placeholders. Use the bundle verifier above for the staged run.
