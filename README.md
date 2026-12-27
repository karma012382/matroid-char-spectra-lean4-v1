# Characteristic spectra of orientable matroids

KΛRMA Research · Release v1.0.3 · MIT License

For every finite set $P$ of primes there is a simple orientable matroid of rank three representable in exactly the characteristics in $P$, and another representable in exactly the characteristics outside $P$, zero included. Let $N$ be the product of the primes in $P$, with $N=1$ for the empty set, and let $s_2$ be the binary digit sum. Both matroids have $16\lfloor\log_2 N\rfloor+10s_2(N)+3$ points. Kahn (1982) realized every finite set, and Reid every cofinite set containing zero, by matroids of rank three with no orientation required. The matroids here are orientable, so every finite set of primes asked about in Question 5.2 of Morales (arXiv:2612.14131), including the empty set, is realized by an orientable matroid of rank three. The DataCite abstract of a Zenodo record by Z. He (DOI 10.5281/zenodo.25117620, concept DOI 10.5281/zenodo.25117619), registered on 12 December 2026 and removed on 18 December, claims an answer to that question using matroids of rank six.

The manuscript also treats the lifting of ten-point configurations modulo $p^2$, small schemes that force a prime characteristic, and orientable rank-three matroids whose spectrum is a single prime.

## Contents

| File | Content |
|---|---|
| MANUSCRIPT.md, MANUSCRIPT.tex, MANUSCRIPT.pdf | Statements, proof outlines and references |
| SUMMARY_KO.md | Summary in Korean |
| lean/ | 105 Lean 4.37.1 modules, in dependency order in lean/modules.txt |
| configurations.json, obstructions.json | Integer certificates |
| verify.py | Integer replay |
| SHA256SUMS.txt | SHA-256 of every other file |

MANUSCRIPT.tex is typeset by two passes of pdfLaTeX.

## Formal statements

Spectrum.Main contains q52 (finite sets), q52_empty (the empty set on 13 points), cofinite (the complementary sets), ex6 and ex15. Spectrum.Plain analyses doubling without a copy. The theorem cofinite gives a representation over every characteristic-zero field supplied as a parameter. The converse classification is the written proof in Section A of the manuscript.

LiftP.Main (axisA_main and axisB_main), Radix.Main (main_axis1, main_axis2 and main_bounds) and SignP.Main (axis1, every_prime and size_Mp) contain the results of Sections 2–7. DesignKit and NatCore provide elementary lemmas. The minimality statements use the hypothesis QBridge and an external enumeration, both described in Section 3 of the manuscript.

## Integer replay

Use Python 3.10 or newer with the standard library.

```text
python -I -B -X utf8 verify.py
python -I -B -X utf8 verify.py --force-fail
```

Expect 55164 checks, FloatOps=0 BAD=0 and exit 0. The second command changes the constant coefficient of a multiplier at 23 in memory. The resulting identity fails and the process exits 1. The option --force-spectrum changes the required coefficient at N = 6 by one and also produces one failed identity and exit 1. Versions below Python 3.10 exit 2 with a version message. Check file integrity with sha256sum -c SHA256SUMS.txt from the root.

Each obstruction contains the prime, ten columns and a left-null vector indexed by dependent triples. Each configuration gives the prime, columns, frame and construction steps, integer multipliers U and constant K. A step records a parameter flag, the new index and pairs spanning incident lines. Coefficients start at degree zero. Extension elements are encoded in base p, low coefficient first, using the monic polynomial mod. Signs follow lexicographic order on increasing triples. Indices start at zero.

For $\mathbb F_{25}$ the data in configurations.json use $t^2+2t+4=0$. Sending the Lean generator $T$ to $2t$ identifies the two models since $(2t)^2-2t-4=4(t^2+2t+4)$ modulo 5.

The replay covers 21 obstructions, 22 prime-plane charts, twelve orientations with their fields, prefix tests below 100 and selected size formulas. The general quantifiers are proved in Lean. Sections 2 and 3 of the manuscript treat the classification of small types. SignP.Main (axis1) proves that every field representing the eleven-point example for 11 has characteristic 11, which excludes characteristic two.

For the constructions of Sections B and C the replay checks gap forcing, symbolic coincidences and point counts for N from 1 through 300. Closed comparisons use all prime divisors, and both modes are tested against zero and the primes through 23. Each cycle has its own variable, which excludes cross-cycle equalities, and the program checks this separation before indexing by cycle. It also verifies the tower size inequalities for 6 and 15 and tests doubling without a copy. These 783946 units are counted separately from the top-level checks. Spectrum.Main proves orientability and the existence of the representing fields for this family.

## Lean sources

All 105 modules compile with Lean 4.37.1 without Mathlib. Two builds from an empty directory produced byte-identical object files. leanchecker and nanoda accepted an export of all 5782 safe declarations and their dependencies with no axioms permitted.

In a fresh copy, the following Bash commands run a serial build in the lean directory. An installed toolchain is the only dependency. The build takes about two minutes and prints three linter warnings, one in LiftP.Chart and two in LiftP.Cert. Lean reports a missing proof as a warning, so check the messages as well as the exit code.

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
