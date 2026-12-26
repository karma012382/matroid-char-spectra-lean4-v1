# Characteristic spectra of orientable matroids

KΛRMA Research · Release v1.0.1 · MIT License

Read MANUSCRIPT.md for the statements, proof outlines and references. MANUSCRIPT.tex is the corresponding source for two passes of pdfLaTeX. SUMMARY_KO.md gives the scope in Korean.

## What changes for a set of primes

Spectrum.Main contains q52, q52_empty, cofinite, ex6 and ex15. Spectrum.Plain explains why doubling without a copy can fail. For a finite prime set use its product, including 1 for the empty set. The open comparison represents every supplied characteristic-zero field. The existence of such a field and the converse classification are paper arguments. See MANUSCRIPT.md for a note on the deleted Zenodo record 25117620 (HTTP 410, spam) and for the exact verification boundary.

For $\mathbb F_{25}$ the data in configurations.json use $t^2+2t+4=0$. Sending the Lean generator $T$ to $2t$ identifies the two models since $(2t)^2-2t-4=4(t^2+2t+4)$ modulo 5.

## Integer replay

From an unpacked copy use Python 3.10 or newer with the standard library.

```text
python -I -B -X utf8 verify.py
python -I -B -X utf8 verify.py --force-fail
```

Expect 55164 checks, FloatOps=0 BAD=0 and exit 0. The second command changes the constant coefficient of a multiplier at 23 in memory. The resulting identity fails and the process exits 1. Versions below Python 3.10 exit 2 with a version message. File integrity is separate. Use sha256sum -c SHA256SUMS.txt from the root before building.

Each obstruction contains the prime, ten columns and a left-null vector indexed by dependent triples. Each configuration gives the prime, columns, frame and construction steps, integer multipliers U and constant K. A step records a parameter flag, the new index and pairs spanning incident lines. Coefficients start at degree zero. Extension elements are encoded in base p, low coefficient first, using the monic polynomial mod. Signs follow lexicographic order on increasing triples. Indices start at zero.

The replay covers 21 obstructions, 22 prime-plane charts, twelve orientations with their fields, prefix tests below 100 and selected size formulas. Classification, general quantifiers and the special exclusion of characteristic two at eleven belong to separate arguments. No exhaustive eleven-point enumeration is shipped.

## Lean sources

Use Lean 4.37.1 without Mathlib. In a fresh copy, the following Bash commands describe a serial build in the lean directory. No network dependencies beyond an installed toolchain are needed. The build takes about two minutes and prints three linter warnings, one in LiftP.Chart and two in LiftP.Cert. Any other message is unexpected. Lean only warns about a missing proof, so check the messages as well as the exit code.

```bash
cd lean
set -eu
export LEAN_PATH="$PWD/build"
mkdir -p build
while read -r m
do
    path=${m//.//}
    mkdir -p "build/$(dirname "$path")"
    lean -j1 -o "build/$path.olean" "$path.lean"
done < modules.txt
```

The earlier entry modules are LiftP.Main (axisA_main and axisB_main), Radix.Main (main_axis1, main_axis2 and main_bounds) and SignP.Main (axis1, every_prime and size_Mp). DesignKit and NatCore provide elementary lemmas. The original kernel checks reported empty axiom lists. Renaming and comment removal were first checked at source level. This edition was then built twice from an empty directory with Lean 4.37.1 on macOS arm64. All 105 object files agreed byte for byte. leanchecker and nanoda accepted an export of all 5782 safe declarations and their dependencies with no axioms permitted. QBridge and external enumeration assumptions remain visible in the manuscript.

The extension checks gap forcing, symbolic coincidences and point counts for N from 1 through 300. Closed comparisons use all prime divisors. Both modes also test zero and primes through 23. Independent cycle variables exclude cross-cycle equalities. The program checks this separation before indexing by cycle. It verifies tower size inequalities for 6 and 15, and tests the unmodified doubling rule. Its 783946 counted units are aggregated separately from the top-level checks. This replay does not rerun the full orientation or extension-field audit for the new family.

The manuscript PDF is distributed separately from this text-only archive.

For a separate negative control use --force-spectrum. It changes the required coefficient at N = 6 by one. Expect one failed identity and exit 1.
