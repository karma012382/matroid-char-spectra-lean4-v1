# Characteristic spectra of orientable matroids

KΛRMA Research · [Concept DOI 10.5281/zenodo.25658273](https://doi.org/10.5281/zenodo.25658273)

v1.1.0 · MIT · Lean 4.37.1

For each finite set of primes, two simple orientable rank-three matroids on the same ground set differ in a single basis. One realizes precisely the prescribed characteristics. The other realizes their complement, including zero.

## Reading the paper

Start with [the paper](MANUSCRIPT.pdf) or [its source](MANUSCRIPT.tex). Theorem 1 answers [Morales, Question 5.2](https://arxiv.org/abs/2612.14131v1) for every finite set, including the empty set. It also answers the rank-three existence part of Question 5.1. The all-rank minimum remains outside the conclusion. Question 5.3 concerns algebraic representations of doubled spikes and is treated separately in [skyho0526's repository](https://github.com/skyho0526/doubled-spike-representability-disproof).

For the example with primes 2 and 3, follow the diagram on page 2 and Example 11 on page 6. Doubling the gap for 3 without a copy forces an extra collinearity in characteristic 3. Sections 3–6 prove the classification. Sections 7–9 treat smaller witnesses, lifting and incidence schemes. Appendix A connects the paper to the declarations. Compile the source three times with pdfLaTeX, with TikZ, Latin Modern and upquote installed.

Read the [full Markdown paper](MANUSCRIPT.md) or the [Korean summary](SUMMARY_KO.md) alongside the PDF. All three use the same section numbers and write $\mathrm{Ch}(M)$ for the characteristic spectrum. The sign function $\chi$ appears in Section 5.

## What is proved

[He’s abstract](https://commons.datacite.org/doi.org/10.5281/zenodo.25117619) claims all finite sets of primes, including the empty set, in rank six with orientable matroids. Theorem 1 gives a rank-three construction. Under the external checks and reduction in Section 8.2, an orientable rank-three matroid representable in positive characteristic but not in characteristic zero needs at least eleven points. Proposition 13 attains eleven at 7 and 11.

Spectrum.Main contains q52, q52_empty and cofinite. Spectrum.WordN gives the common size. Spectrum.Plain shows what goes wrong without copies. The general restriction on spectra is proved in the paper. The classification of the 163 listed types is distinct from exhaustiveness of the list. The conditional minimum sizes additionally use QBridge, reduction to cores and an external eleven-point enumeration. These assumptions play no role in Theorem 1.

## Verification

The 105 source files in lean/ use the order in lean/modules.txt. The replay reads configurations.json and obstructions.json. All of these files, verify.py, the toolchain pin and LICENSE are byte-identical to v1.0.3. SHA256SUMS.txt covers every other package file.

### Integer replay

Use Python 3.10 or newer with the standard library.

```text
python -I -B -X utf8 verify.py
python -I -B -X utf8 verify.py --force-fail
```

Expect 55164 checks, FloatOps=0 BAD=0 and exit 0. The second command changes the constant coefficient of a multiplier at 23 in memory. The resulting identity fails and the process exits 1. The option --force-spectrum changes the required coefficient at N = 6 by one and also produces one failed identity and exit 1. Versions below Python 3.10 exit 2 with a version message. Check file integrity with sha256sum -c SHA256SUMS.txt from the root.

Each obstruction contains the prime, ten columns and a left-null vector indexed by dependent triples. Each configuration gives the prime, columns, frame and construction steps, integer multipliers U and constant K. A step records a parameter flag, the new index and pairs spanning incident lines. Coefficients start at degree zero. Extension elements are encoded in base p, low coefficient first, using the monic polynomial mod. Signs follow lexicographic order on increasing triples. Indices start at zero.

For $\mathbb F_{25}$ the data in configurations.json use $t^2+2t+4=0$. Sending the Lean generator $T$ to $2t$ identifies the two models since $(2t)^2-2t-4=4(t^2+2t+4)$ modulo 5.

The integer checks cover 21 lift obstructions, 22 charts, twelve orientations and both spectrum patterns for N from 1 through 300. They complement the general Lean proofs.

### Lean build

In a fresh copy, the following Bash commands run a serial build in the lean directory. An installed toolchain is the only dependency. The build takes a few minutes and prints three linter warnings, one in LiftP.Chart and two in LiftP.Cert. Lean reports a missing proof as a warning, so check the messages as well as the exit code.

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

To inspect the principal axiom dependencies from the same shell, run

~~~bash
printf '%s\n' 'import Spectrum.Main' '#print axioms Spectrum.q52' '#print axioms Spectrum.cofinite' | lean -j1 --stdin
~~~

## Use of AI

Large language models (Claude Opus, Gemini, and GPT/Codex) were used in proof search, exact-integer verification, Lean 4 formalization, and drafting. KΛRMA Research directed the research, set the verification standards, reviewed all results, and takes full responsibility for the content.
