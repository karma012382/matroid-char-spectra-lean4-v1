# Characteristic spectra of orientable matroids

KΛRMA Research · [Concept DOI 10.5281/zenodo.25658273](https://doi.org/10.5281/zenodo.25658273)

v1.1.0 · [PDF](MANUSCRIPT.pdf) · [LaTeX source](MANUSCRIPT.tex) · [한국어 요약](SUMMARY_KO.md)

## Abstract

A single collinearity can decide whether a projective configuration exists in exactly the characteristics $2$ and $3$, or in every characteristic except those two. We construct such a pair for any prescribed finite set of primes. Both matroids are simple, orientable and of rank three. The proof encodes an integer by additions on three concurrent lines and obtains the orientation from a separate real configuration.

## 1. Which characteristics can occur?

A real point configuration gives a sign to every ordered triangle. The signs remember its orientation and the zeros record its collinearities. One can keep the sign axioms after losing all real realizations. How much arithmetic freedom does this leave for the collinearities?

For a finite matroid $M$, write $\mathrm{Ch}(M)$ for the characteristics of commutative fields over which a matrix represents $M$, with its nonzero maximal minors indexing precisely the bases. We allow extensions of the prime field. An orientation is a chirotope on these bases. We ask only for its existence, independently of the representing field. Write $\mathcal{P}$ for the primes and $s_2$ for the binary digit sum.

### Theorem 1

For every finite $P\subseteq\mathcal{P}$, put $N=\prod_{p\in P}p$, with empty product $1$. There are simple orientable rank-three matroids $M_N$ and $M_N^\circ$ on the same

```math
n=16\lfloor\log_2 N\rfloor+10s_2(N)+3
```

elements, differing in just one basis, with

```math
\mathrm{Ch}(M_N)=P,\qquad \mathrm{Ch}(M_N^\circ)=\lbrace 0\rbrace\cup(\mathcal{P}\setminus P).
```

Each allowed prime admits a finite representing field. The second matroid is representable over every field of characteristic zero. These two forms of spectrum exhaust the possibilities for all finite matroids.

Morales [7, Theorem 1.4] realizes $\lbrace p\rbrace$ by an orientable doubled spike of rank $2p+2$. Question 5.2 of that paper asks which finite sets occur for orientable matroids. Theorem 1 gives every set, including the empty one. The nine-point non-Pappus matroid already gives an orientable example with empty spectrum by relaxing a line of the real Pappus configuration. Taking $P=\lbrace p\rbrace$ also answers the rank-three existence part of Question 5.1. The minimum size across ranks is a separate problem.

Kahn and Reid already realized the two forms in rank three without prescribing an orientation [1, Proposition 2.5]. Reid's examples admit real representations. The challenge for nonempty finite spectra is to produce signs when characteristic zero is forbidden.

## 2. Overview of the construction and proof

Think of a pair of points on one line as marking a gap. A second pair can mark the same gap elsewhere. This distinction between position and difference lets us copy a number without repeating a point. We measure all gaps relative to a reference gap $d_0$, and choose the unit $\delta=d_1-d_0$ by requiring one triple to be noncollinear.

Two other lines turn these measurements into arithmetic. Project through a marked point to go from one line to the other, then project back through a different point. A sequence of such moves returns to its starting point exactly when the signed displacements sum to zero. Two moves compare gaps, and four moves add them.

Read the binary digits of $N$ from left to right. Each doubling first makes a copy, then adds the two copies. We obtain a final gap $d_f$ with $d_f-d_0=N\delta$. Requiring the last comparison to close gives one matroid. Requiring it to miss gives the other.

There are two separate existence problems. Over an allowed field we must avoid every accidental incidence. Over the reals we deliberately allow extra incidences, then turn just those triples into bases while keeping a consistent choice of signs. This second argument works even when no field can represent the result.

### Example 2 (The two primes $2$ and $3$)

Since $6=(110)_2$, we double $1$, add $1$, then double $3$. Each entry below stands for the excess of a gap over $d_0$, in units of $\delta$.

```text
  1 ──add──▶ 2 ──+1──▶ 3 ──add──▶ 6 ──┬── close    6δ = 0
  │          ▲         │          ▲   └── miss     6δ ≠ 0
  └─ copy 1 ─┘         └─ copy 3 ─┘
```

The two copies cost six points each and the three additions cost ten each. With thirteen points for the initial pairs, the common point and the two comparisons, the total is $13+12+30=55$. In characteristic $3$ the gap for $3$ already equals $d_0$. Adding this gap to itself without a copy would then make $A_0^+$, $B_3$ and $C_0$ collinear, as Example 11 shows. The copy has its own endpoints and avoids this incidence.

### Related constructions

The abstract of He [4] claims every finite set of primes, including the empty set, using orientable matroids of rank six. It also describes a thirteen-point rank-three example for $\lbrace 13\rbrace$. The nineteen-point example for $\lbrace 103\rbrace$ in [9] predates this paper. The cycles below share the idea of independent parameters with the triangular construction of Chen, Li and Wang [3, Section 3]. Concurrency makes the arithmetic additive here.

Morales's Question 5.3 concerns *algebraic* representations of the doubled spike constructed there. On 21 December 2026, skyho0526 [8] posted an AI-generated Lean proof excluding positive characteristics other than $p$ for that question. Our theorem concerns linear representations of a different family.

## 3. Arithmetic on three lines

Choose three distinct lines through a marked point $O$. In any realization we may write the points, as columns, in the form

```math
O=(0,0,1),\quad A(a)=(1,0,a),\quad B(b)=(0,1,b),\quad C(c)=(1,1,c). \tag{1}
```

Indeed, in the quotient by $O$ the first two directions give a basis. Rescale these vectors so that their sum gives the third direction, then scale each column. The determinant of the last three columns is $c-a-b$. Thus a line meeting all three arms gives exactly the equation $a+b=c$.

### Definition 3 (A step and a comparison)

Mark two points $A_i^-,A_i^+$ for each index $i$ and write $a_i^\pm$ for their coordinates. Set $d_i=a_i^+-a_i^-$. For signed labels $u,v$ a step $(u,v)$ uses the two collinearities

```math
c_s=b_s+a_u,\qquad b_{s+1}=c_s-a_v. \tag{2}
```

A cycle of length $\ell$ uses fresh $B_s,C_s$ for $0\le s<\ell$, with indices read cyclically. A closed cycle requires both equations at every step. An open comparison reverses just the final equality to an inequality.

In particular an open comparison still uses the original point $B_0$ in its final test. There is no new point $B_\ell$. All points on each arm, including $O$, are to be collinear. Among triples meeting the three arms away from $O$, only the specified equalities give collinearities. Every remaining triple of distinct points is to be a basis. We justify these prescriptions in Section 5.

### Lemma 4 (Gap arithmetic)

The following lists of steps implement comparison and addition.

```math
\begin{array}{ll}
 (i^+,k^+),\ (k^-,i^-)&d_i=d_k,\\[2pt]
 (i^+,k^+),\ (j^+,0^+),\ (k^-,i^-),\ (0^-,j^-)&d_i+d_j=d_k+d_0.
\end{array}
```

Opening the first cycle tests $d_i\ne d_k$.

**Proof.** Starting from $b_0$, use (2) up to the final return. The proposed return coordinate minus $b_0$ is $\sum_s(a_{u_s}-a_{v_s})$. It equals $d_i-d_k$ in the first row and $d_i+d_j-d_k-d_0$ in the second. Thus the last test has exactly the advertised meaning once the preceding incidences hold.

### Definition 5 (The two patterns)

Start with indices $0,1$ of values $v_0=0,v_1=1$. Use an open comparison of $1$ with $0$. Beginning at index $1$, process each bit after the leading one of $N$. Copy the current value to a fresh index by a closed comparison, then add the copy and the current value into a new index. For a one bit, add the result and the original unit into another new index. In each case continue from the last index created. Compare the final index $f$ with $0$ in a separate cycle, closed for $M_N$ and open for $M_N^\circ$.

## 4. Realizations over fields

In every realization, Lemma 4 gives $\delta=d_1-d_0\ne0$ and, inductively,

```math
d_i-d_0=v_i\delta,\qquad d_f-d_0=N\delta . \tag{3}
```

The last test forces $N=0$ in the field for the closed pattern and $N\ne0$ for the open one. To prove sufficiency we must also check all triples on which the construction imposed no equality.

### Lemma 6 (Separation)

In a field satisfying the final test, assign independent indeterminates $D,T_i$ and one $R$ per cycle. Set

```math
a_i^-=T_i,\qquad a_i^+=T_i+D+v_i,\qquad b_0=R
```

and use (2) successively to define the other coordinates. As affine forms, points on the same arm are distinct and the only transversal identities are the prescribed ones.

**Proof.** The $T_i$ and $D$ distinguish the first-arm points. The coefficient of $R$ separates cycles, so $c_r-b_s$ can equal an $a$ only within one cycle. For a comparison the two $b$ forms differ by a term with $T_i-T_k$, and the two $c$ forms differ by a term with $D$. Its four possible pairs $(c_r,b_s)$ are exactly the four tests. Each difference has the $T$ and $D$ coefficients of the designated endpoint, and the open test misses by a nonzero constant.

For an addition, retain only the $T$ terms, writing $I=T_i,J=T_j,K=T_k,H=T_0$. The four indices are distinct, even for doubling. The recursion gives

```math
\begin{array}{c|cccc}
s&0&1&2&3\\ \hline
 b_s&0&I-K&I-K+J-H&J-H\\
 c_s&I&I-K+J&I+J-H&J
\end{array}
```

Within either row all supports differ. For $s=r$ or $s=r+1$ modulo four, $c_r-b_s$ is the required endpoint by construction, including the return by Lemma 4. For the eight remaining pairs the $T$ part has three distinct terms with coefficients $\pm1$. It cannot be a single $T$ in any characteristic. This proves the claim, including characteristic two.

### Proposition 7

For either pattern on $n$ points, every field with more than $\binom{n}{2}+\binom{n}{3}$ elements satisfying its final test realizes exactly that pattern.

**Proof.** Each forbidden coincidence on an arm or extra transversal incidence excludes at most one proper affine hyperplane in parameter space. Choose each parameter from a fixed set of $q>\binom{n}{2}+\binom{n}{3}$ field elements. For any nonconstant equation, fixing all but one variable with nonzero coefficient leaves at most one choice for the last. The excluded fraction is at most $(\binom{n}{2}+\binom{n}{3})/q<1$. Triples involving $O$ or two points of one arm have the required status directly from (1).

## 5. An orientation even for the empty spectrum

If $N=1$, the closed pattern compares the very same two gaps twice and demands opposite answers. We cannot infer even the matroid axioms from a field representation in this case. Instead we start with all comparisons closed and change the status of a few triples.

### Definition 8 (Rank-three orientation)

An orientation of a rank-three matroid is an alternating sign function $\chi$ on ordered triples, nonzero exactly on bases, satisfying the three-term sign axiom. With $[ab]=\chi(x,a,b)$, the products

```math
[ab][cd],\qquad -[ac][bd],\qquad [ad][bc] \tag{4}
```

are all zero or contain both signs, for every $x,a,b,c,d$.

### Lemma 9 (Relaxing a three-point line)

In a simple oriented matroid of rank three let $L$ be a line consisting of precisely three elements. Adjoin $L$ to the bases. Either choice of sign on one ordering of $L$, extended by alternation, gives an orientation of the enlarged set of bases.

**Proof.** For basis exchange only pairs involving $L$ need attention. Removing one element of $L$ leaves a pair spanning $L$, and an old basis contains an element outside $L$. In the other direction let $U$ be an old basis and remove $e\in U\setminus L$. If the remaining pair spans $L$, complete it to $L$. Otherwise its line contains at most one point of $L$, so a point of $L$ off that line completes an old basis.

For distinct labels suppose $\lbrace x,a,b\rbrace=L$, after reordering. Each of $[ac],[ad],[bc],[bd]$ is nonzero because $c,d$ lie outside $L$. The last two products in (4) therefore already have opposite signs. Only the first can change. Repeated labels satisfy the axiom by alternation.

### Proposition 10

Both patterns define simple orientable matroids of rank three.

**Proof.** In the affine forms of Lemma 6 replace all $v_i$ by zero over the reals. The support calculation still applies, and now every comparison closes. Choose parameters avoiding all other coincidences as in Proposition 7. The resulting real configuration has determinant signs satisfying (4) by the three-term determinant identity.

Every line to be opened meets the three arms in exactly one marked point each and misses $O$. It is therefore a three-point line. Apply Lemma 9 to these lines in turn. Distinct such lines share at most one point, so the later triples remain three-point lines. All original bases remain bases, hence every pair still extends to a basis. The only changes are the requested missing incidences.

## 6. Completing the classification

**Proof of Theorem 1.** Proposition 10 gives the two matroids, with just the last triple changing from a nonbasis to a basis. Equation (3) and Proposition 7 determine their spectra, since every prime admits arbitrarily large finite extensions and every characteristic-zero field is infinite. Write $h=\lfloor\log_2 N\rfloor$. There are $h$ copies and $h+s_2(N)-1$ additions. Each uses two new first-arm points and respectively four or eight further points. Counting $O$, the two initial pairs and the two comparison cycles gives

```math
1+4+8+6h+10(h+s_2(N)-1)=16h+10s_2(N)+3.
```

For completeness we give the classical necessity argument [1]. Rank zero gives the full spectrum. For rank $r>0$ use a generic $r$-row matrix $X$ over $\mathbb{Z}$ with columns indexed by the ground set. In the polynomial ring in its entries and one variable $u$, impose

```math
\det X_S=0\quad (|S|=r,\ S\text{ a nonbasis}),\qquad
 u\prod_{B\text{ a basis}}\det X_B=1.
```

Write $A$ for the quotient. Its field points are precisely representations with the inverse product recorded. If zero is absent, $A\otimes\mathbb{Q}=0$, since a nonzero ring here has a field quotient. Thus some nonzero integer kills $1_A$ and only its prime divisors can occur.

Otherwise a maximal ideal of $A\otimes\mathbb{Q}$ gives a number field by Zariski's lemma. Clear denominators of the images of all generators, including $u$, so they lie in the ring of integers localized at one nonzero integer $d$. Reduction at a prime ideal above any prime not dividing $d$ gives a field point. This proves cofiniteness.

### Why doubling needs care

### Example 11 (Dropping the copy)

Suppose we use $j=i$ in a doubling. The last two steps and the first step now give

```math
c_2-b_0-a_0^-=2(a_i^--a_0^-),\qquad
 c_0-b_3-a_0^+=d_i-d_0 .
```

Both triples must be bases. The first excludes characteristic two and the second excludes every prime dividing the current value $v_i$. For $N=6$, the successive doublings start at $1$ and $3$. Neither prime divisor survives. At $N=15$, the doublings start at $1,3,7$, leaving only $5$.

Indeed, with $J=I$ the only new possible single-variable differences in the table of Lemma 6, in odd characteristic, are $c_0-b_3$ and $c_3-b_1$. Their differences from $a_0^+$ and $a_k^-$ respectively are $d_i-d_0$ and $d_k-d_i=d_i-d_0$ in the normalized model. Thus the same avoidance argument works whenever every doubled value is nonzero.

## 7. Smaller witnesses for one prime

### Corollary 12

For an odd prime $p$ one can realize $\lbrace p\rbrace$ by a simple orientable rank-three matroid on

```math
13+10\bigl(\lfloor\log_2 p\rfloor+s_2(p)-1\bigr)
```

points. For $p=2$ the construction with a copy uses $29$ points.

**Proof.** Omit the copies for odd $p$. Each doubled value is a positive integer less than $p$, so Example 11 and the preceding calculation give a realization over a large finite extension. To orient it, put all values equal to zero in the real model. In the table with $J=I$, the $b$ entries remain distinct, as do the $c$ entries once the $D$ coefficients are restored ($c_0$ has coefficient one and $c_3$ zero). Any extra transversal lines are three-point lines and can be relaxed as in Proposition 10. The count follows by subtracting six per omitted copy.

For $p\ge 2^{28}$ the prime field itself suffices. Indeed for $h=\lfloor\log_2 p\rfloor$ we have $n\le13+20h$, and $(13+20h)^3/6<2^h$ at $h=28$ and thereafter, since the left side grows by a factor less than two per step. Smaller examples can be found by fixing a projective frame and prescribing intersections one at a time.

### Proposition 13 (Small examples)

There are simple orientable rank-three matroids with spectrum $\lbrace p\rbrace$ and the sizes and representing fields below.

```math
\begin{array}{lcc}
\hline
p&\text{points}&\text{field order}\\ \hline
2,3,5&12&8,9,25\ \text{respectively}\\
7,11&11&p\\
13,17,19,23,29,31,41&12&p\\
\end{array}
```

**Proof by certificates.** For each row the columns in `configurations.json` give the bases by nonzero determinants. For the first row use the irreducible polynomials $T^3-T-1$, $T^2-T-1$ and $T^2-T-4$ in order. Check the supplied signs on increasing triples for the same support. For each fixed $x$ it suffices to test (4) on increasing quadruples avoiding $x$, since a permutation permutes the products up to a common sign.

To recover the characteristic, normalize four points to a frame and express subsequent intersections by cross products. The remaining collinearities give polynomials $F_j$ in a line parameter. The certificates give integer polynomials $U_j$ with $\sum U_j F_j=\pm p$, except for $p=11$, where the absolute constant is $22$. In characteristic two a required equation then reads $(x+1)^3=0$. At $x=1$ a required basis degenerates. This excludes even extensions of characteristic two.

## 8. Two further questions about incidences

The same determinant has two other uses. Its first variation detects whether a given realization lifts. An integer identity among several determinants can rule out every realization in characteristic zero. These tests have different quantifiers.

### Definition 14

A strong realization of a labelled incidence pattern uses distinct projective points and preserves both collinear and noncollinear triples. A superfiguration has at least three lines of size at least three through each point. Write $m(p)$ for the smallest number of points in a pattern with a strong realization over $\mathbb{F}_p$ and none over any characteristic-zero field, as in [5, Question 4.4]. Here no orientation is required.

### 8.1 Lifting a given realization

### Proposition 15

Among the $163$ listed superfigurations on seven through ten points, the following are exactly the cases in which some strong realization over $\mathbb{F}_p$, $p\ge7$ prime, fails to lift to $\mathbb{Z}/p^2\mathbb{Z}$. The indices start at zero in the ten-point list.

```math
\begin{array}{crl}
\hline p&\text{count}&\text{indices}\\ \hline
7&5&32,78,91,146,147\\
11&7&7,94,95,96,123,128,150\\
23&8&0,79,80,87,90,93,104,133\\
37&1&127\\
\end{array}
```

**Proof by certificates.** Choose integer columns $u$ lifting the given residues. For each prescribed zero determinant $f_t$ put $r_t=f_t(u)/p$, and let $J$ be the Jacobian of the $f_t$ at $u$. Expanding at $u+pv$ gives the precise criterion

```math
Jv=-r\pmod p .
```

Higher terms vanish modulo $p^2$, and every nonzero minor modulo $p$ stays a unit. Each of the 21 obstructions supplies columns and a row $w$ with $wJ=0$ and $wr\ne0$ modulo $p$. These rule out all choices of lifts of the columns.

For the converse the certificates cover each listed type by coordinate charts. After fixing a frame, intersections are double cross products and the nonzero minors are retained as inequalities. A free parameter lifts arbitrarily. For a residual equation with a unit partial derivative one solves the displayed system in that variable. The remaining charts use simultaneous corrections or a second choice of frame, with exceptional residues tested separately. For instance, for type 127 the two exceptional prime lists above five are $\lbrace 37,43,139\rbrace$ and $\lbrace 7,11,23,37,467\rbrace$. Only 37 survives both. The full list of chart deductions is checked in the accompanying formal proof.

The enumeration $1+1+10+151=163$ comes from the classification discussed in [5]. The proposition uses that explicit list. A failed lift at a particular point does not preclude a different realization in characteristic zero.

### 8.2 Excluding characteristic zero

### Proposition 16

For primes $7\le p\le23$ we have $m(p)\le11$, and for primes $29\le p\le97$ we have $m(p)\le12$. Also $m(2)\le7$, $m(3)\le9$ and $m(5)\le10$.

**Proof by certificates.** For the 22 primes from 7 through 97, normalize a frame to the coordinate vectors and their sum. A further point on the line through $a,b$ distinct from $b$ has the form $a+xb$ up to scale. As in Proposition 13, each chart supplies a realization and an identity $\sum U_jF_j=K\ne0$ over $\mathbb{Z}[x]$. For instance, at $23$ the equations $f=1+2x-x^2$ and $g=-1+x+2x^3$ vanish at $6$ modulo $23$, while

```math
(21-6x+22x^2)f+(-25+11x)g=46.
```

Hence no common zero exists in characteristic zero. The full list starts with the 151 ten-point cases. For $2,3,5$ the listed cases with indices $151,161,59$ in the full list supply the three witnesses.

### Corollary 17 (Conditional minima)

Assume the exhaustive reduction to superfigurations, the classification through ten points, the local-to-characteristic-zero implication and the eleven-point enumeration described below. Then the bounds in Proposition 16 are equalities.

**Proof.** The reduction deletes points lying on at most two long lines. In reversing a deletion one must preserve the nonzero minors, whether the new point is free, lies on one line or is a prescribed intersection. We assume the reduction takes a minimal example to a listed core of no greater size with the same two field properties.

Of the $163$ types, $48$ have an empty characteristic-zero fibre and none of those has a prime-field realization for $p\ge7$. For the other $115$ the local data give compatible approximations at a prime $q$. The implication used here is that these data yield a realization in characteristic zero via the $q$-adic field. For $2,3,5$ the list excludes smaller sizes under the same hypotheses. The separate enumeration of $16{,}234$ eleven-point superfigurations gives the following counts of pairs with both properties.

```math
\begin{array}{c|rrrrrrrr}
 p&3&5&7&11&13&17&19&23\\ \hline
 \text{pairs}&1&88&163&39&17&5&2&1
\end{array}
```

There are no pairs for $p\ge29$ under this enumeration. Together these exclusions give all the lower bounds.

### What changes with an orientation?

Section 5 of [version 1.0.3](https://doi.org/10.5281/zenodo.25673106) of this paper reports that, among the $48$ types, unit identities exclude $24$ over every field and signs exclude $23$ more. For the last type, $2x(x-1)^3=0$ forces a zero column unless the characteristic is two, and there two columns are parallel. With these external checks and the corresponding reduction, an orientable rank-three matroid that is representable in some positive characteristic but not in characteristic zero has at least eleven points. Proposition 13 attains eleven at $7$ and $11$. Of the $316$ prime-field pairs, $314$ fail the sign test. This count concerns prime fields only.

## 9. A short construction in negative base

One can force a prime characteristic with fewer points if one drops the orientation requirement. The following construction uses two parallel levels to perform a multiplication and a digit addition in one projection.

### Theorem 18

Let $p$ be prime and $2\le B\le p-2$. A strong incidence pattern on $2B+7+\lfloor\log_B p\rfloor$ points is realizable over a field precisely when it has characteristic $p$.

**Proof.** Mark the points at infinity in the horizontal, vertical and slope-one directions, and put $P_i=(i,0)$ and $Q_i=(i,1)$ for $0\le i\le B$. The first two directions with $P_0,Q_1$ form a frame. The diagonal $P_0Q_1$ fixes the third direction. Vertical and diagonal intersections then recover the grid. On the vertical axis the lines $P_1Q_B$ and $Q_1P_B$ give levels

```math
a=-1/(B-1),\qquad z=B/(B-1).
```

The marked levels are distinct from each other and from $0,1$ in $\mathbb{F}_p$. Conversely, distinct grid points and levels force $B-1$ and $B+1$ to be nonzero in any realization.

Start on the axis at level $a$. Project through $P_d$ to level $z$, then through $Q_e$ back to level $a$, continuing alternately. At either step with digit $d$ the ratio of signed vertical distances from the projection centre is $-B$. Hence the horizontal coordinate changes by

```math
X\longmapsto -BX+(B+1)d.
```

Put $h=\lfloor\log_B p\rfloor$. Starting at $n_0=(-1)^hp$, choose $0\le d_j<B$ congruent to $n_j$ modulo $B$ and put $n_{j+1}=(d_j-n_j)/B$ for $h$ steps. The signs alternate and the absolute values round $|n_j|/B$ down for positive $n_j$ and up for negative $n_j$. Thus $\lfloor p/B^j\rfloor\le |n_j|\le\lceil p/B^j\rceil$ and $1\le n_h\le B$.

Read $n_h,d_{h-1},\ldots,d_0$ in that order. After each projection the coordinate is $(B+1)$ times the corresponding prefix $n_j$. The proper prefixes have absolute value between $1$ and $p-1$. On the same level their signs agree and magnitudes strictly increase in reading order, since $|n_j|>|n_{j+2}|$ whenever both occur. Thus no intermediate point coincides with another or the axis. The final point returns to the axis over $\mathbb{F}_p$. Record all incidences there. In any realization the same projections force $(B+1)(-1)^hp=0$, hence characteristic $p$. Conversely the prime-field configuration works over every extension. There are $2B+2$ grid points, three directions, two axis points and $h$ intermediate points.

For $B=4$ this gives 24 points at $1{,}000{,}003$ and 30 at $2^{31}-1$. Choosing $B=\lfloor\log p/(\log\log p)^2\rfloor$ for large $p$ gives $2B=o(\log p/\log\log p)$ and $\log B\sim\log\log p$, hence $m(p)\le(1+o(1))\log p/\log\log p$.

## Appendix A. Formal Verification in Lean 4

The 105 modules use Lean 4.37.1 without Mathlib. Elementary algebra in `DesignKit` and `NatCore` supports the geometry. The first part of each module name gives the namespace for the declarations below.

| Result | Module | Declarations |
|---|---|---|
| Theorem 1, finite sets | `Spectrum.Main` | `q52`, `q52_empty` |
| Complement and fields | `Spectrum.Main` | `cofinite`, `MC_iff`, `MC_char0` |
| Common size | `Spectrum.WordN` | `Nn_eq` |
| The cases $N = 6, 15$ | `Spectrum.Main` | `ex6`, `ex15` |
| Example 11 | `Spectrum.Plain` | `plain6`, `plain15` |
| Corollary 12 | `SignP.Main` | `axis2`, `size_Mp`, `every_prime` |
| Prime field, $p\ge 2^{28}$ | `SignP.Main` | `axis2_large` |
| Proposition 13 | `SignP.Main` | `axis1` |
| Proposition 15 | `LiftP.Main` | `axisA_main` |
| Proposition 16, $p=2,3,5$ | `LiftP.Main` | `axisB_main` |
| Listed types, Corollary 17 | `LiftP.Main` | `axisB_split`, `axisB_main` |
| Proposition 16, $7\le p\le97$ | `Radix.Main` | `main_axis1` |
| Theorem 18 | `Radix.Main` | `main_axis2` |
| Size comparisons | `Radix.Main` | `main_bounds` |

The formal rank-three structure records ordered bases, exchange and the three-term sign condition. The complement theorem takes a characteristic-zero field as an input. In the text we may take $\mathbb{Q}$. The common size follows separately from the count for both matroids. The one-basis comparison follows from Definition 5. The classical necessity argument and the asymptotic estimate are written proofs. The local implication in Corollary 17 is the hypothesis `QBridge`. The enumeration at eleven points and the external sign exclusions are separate inputs.

### Reproduction

Run the following in Bash from the package root with the pinned toolchain installed. The second command alters a certificate in memory and should exit with status 1. The last command checks the axiom dependencies of two theorems.

```bash
python -I -B -X utf8 verify.py
python -I -B -X utf8 verify.py --force-fail
cd lean
set -eu
export LEAN_PATH="$PWD/build"
while read -r m; do
  path=$(echo "$m" | tr . /)
  mkdir -p "build/$(dirname "$path")"
  lean -j1 -o "build/$path.olean" "$path.lean"
done < modules.txt
printf '%s\n' 'import Spectrum.Main' '#print axioms Spectrum.q52' \
  '#print axioms Spectrum.cofinite' | lean -j1 --stdin
```

The integer replay tests the two patterns for $1\le N\le300$, the 21 obstructions, 22 prime-field charts and twelve orientations. The quantified theorems use the formal proofs. For the order-25 example, the data use $t^2+2t+4=0$. Substituting $T=2t$ gives $T^2-T-4=4(t^2+2t+4)$ modulo five.

## Notes on sources

The classical restrictions on spectra are due to Rado and Vámos. See Oxley [10, Propositions 6.8.2 and 6.8.3]. For the rank-three constructions of Kahn [6] and Reid see [1, Proposition 2.5 and its proof]. The Gordon and Brylawski benchmark $2\lfloor\log_2(p+1)\rfloor+6$ is described in [2, Definition 17 and Proposition 19]. The explicit bounds in the Lean development (`Radix.main_bounds`) improve it for every prime except $5$, where the displayed witness ties it.

The literature check on 29 December 2026 covered arXiv, GitHub and Zenodo metadata through DataCite. The record for [4] was registered on 12 December and removed on 18 December 2026. Our description refers to its surviving abstract. In [8] the formal statement concerns algebraic independence over a base field. This differs from the determinant test in (1).

### Use of AI

Large language models (Claude Opus, Gemini, and GPT/Codex) were used in proof search, exact-integer verification, Lean 4 formalization, and drafting. KΛRMA Research directed the research, set the verification standards, reviewed all results, and takes full responsibility for the content.

## References

1. K. Bérczi, B. Gehér, A. Imolay, L. Lovász, C. Padró and T. Schwarcz.
Interaction between skew-representability, tensor products, extension properties, and rank inequalities. [arXiv:2507.10709](https://arxiv.org/abs/2507.10709).

2. D. Cartwright and D. Varghese. Characteristic sets of matroids.
[arXiv:2212.00095](https://arxiv.org/abs/2212.00095).

3. Y. Chen, A. Li and S. Wang. Skew characteristic sets of matroids.
[arXiv:2612.26370](https://arxiv.org/abs/2612.26370).

4. Z. He. Exact characteristic spectra of orientable matroids and a rank-three witness in characteristic thirteen. [DataCite abstract, doi:10.5281/zenodo.25117619](https://commons.datacite.org/doi.org/10.5281/zenodo.25117619).
[Zenodo record 25117620](https://zenodo.org/records/25117620).

5. K. Isham, N. Kaplan, S. Kimport, R. Lawrence, L. Peilen and M. Weinreich.
Configurations of 10 points and their incidence varieties.
[arXiv:2507.09829](https://arxiv.org/abs/2507.09829).

6. J. Kahn. Characteristic sets of matroids.
*J. London Math. Soc.* (2) **26** (1982), 207–217.

7. S. Morales. Orientable matroids representable only in characteristic $p$.
[arXiv:2612.14131v1](https://arxiv.org/abs/2612.14131v1), 9 December 2026.

8. skyho0526. Disproof of algebraic representability of the doubled spike in other positive characteristics.
[GitHub, commit 6c35258](https://github.com/skyho0526/doubled-spike-representability-disproof/tree/6c352580d13062b205ccc6b607da91517b338e9a), 21 December 2026.

9. The Omega Institute. Morales Question 5.1 in rank three.
[trureturing, MoralesRankThree](https://www.trureturing.org/research/morales-2026-rank-three-orientable-matroid/). [Construction dated 10 December 2026](https://github.com/the-omega-institute/trureturing/commit/d01af7086de5e22d2e013e292f03f3b1968811bb).

10. J. Oxley. *Matroid Theory*. Second edition. Oxford University Press, 2011. [doi:10.1093/acprof:oso/9780198566946.001.0001](https://doi.org/10.1093/acprof:oso/9780198566946.001.0001).
