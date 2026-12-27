# Characteristic spectra of orientable matroids

KΛRMA Research · v1.0.3

## A. The classification in rank three

For a finite matroid $M$ of rank $r$, let $\chi(M)$ consist of the characteristics of commutative fields admitting an $r$-row representation. Its nonzero maximal minors index exactly the bases. We allow field extensions. Orientability asks for a chirotope with this support. A representation need not induce the orientation.

### Main theorem

Orientability imposes no restriction on the possible characteristic spectra of finite matroids. Simple orientable matroids of rank three already realize every such spectrum. Writing $\mathcal P$ for the primes, the complete list is

$$P \qquad\text{and}\qquad \{0\}\cup(\mathcal P\setminus P),\qquad P\subseteq\mathcal P\text{ finite}.$$

In particular every finite set, including the empty set, is the spectrum of a simple orientable matroid of rank three. The theorem describes the range of $\chi$ as the matroid varies. Question 5.2 of Morales [M, p. 11] asks which finite sets occur, with no condition on the rank. The DataCite abstract of a Zenodo record by Z. He claims an answer using matroids of rank six (Section D).

### Necessity over fields

Rank zero gives the full spectrum. Otherwise take a generic $r$ by $n$ matrix over the integers. Form the ring $A$ by adjoining one variable $u$ and imposing zero determinants on nonbases of size $r$, together with $u\prod_B\det X_B=1$ over bases $B$. A field point records exactly a representation.

If zero is absent, $A\otimes\mathbb Q$ is the zero ring, since any nonzero ring here has a field quotient. Clearing denominators gives $m1_A=0$ for some nonzero integer $m$. Every possible characteristic divides $m$.

If zero occurs, [BFKM, v3, Theorem 1.1, p. 3] gives a representation over a number field. Invert one integer $d$ to make all entries and the reciprocal product integral over $\mathbb Z[1/d]$. The algebra they generate is finite integral over this base. For every prime outside the divisors of $d$, lying over and reduction give a field point. Equivalently the integer equations above have a complex zero and [BFKM, Theorem 3.4, pp. 19–20] gives nonzero reductions for all sufficiently large primes. A residue field suffices.

## B. Realizing both choices

Set $N=\prod_{p\in P}p$, with empty product one. The two witnesses have the same number of points. With $s_2$ the binary digit sum, this number is

$$n=16\lfloor\log_2 N\rfloor+10s_2(N)+3\le 26\lfloor\log_2 N\rfloor+13.$$

### Table 1. The last incidence

|$N$|Points|Closed spectrum|Open spectrum|
|---|---|---|---|
|1|13|$\varnothing$|All characteristics|
|6|55|$\{2,3\}$|All except 2 and 3|
|15|91|$\{3,5\}$|All except 3 and 5|

### Why copying matters

Use the three concurrent lines and the two cycles described in Section 6. A direct doubling uses the same index twice. The resulting extra dependences rule out both candidate characteristics at 6 and leave only 5 at 15 (Spectrum.Plain). Instead copy the current gap to a new index by an equality cycle before every doubling. Add the two distinct indices, then add one if required. Starting with 13 points, a copy costs six and an addition ten. Each bit after the leading one therefore costs sixteen plus ten for a one.

Write $\delta=d_1-d_0$. One missing incidence enforces $\delta\ne0$. Telescoping the cycles gives $d_i-d_0=v_i\delta$ for every binary intermediate value. Close the final comparison with $d_0$ to require $N\delta=0$, or omit its last incidence to require $N\delta\ne0$. These conditions are necessary in every field.

Conversely use the bit values as offsets. Distinct summand indices give the genericity condition even when intermediate values vanish (Spectrum.Chain). Independent tags separate the remaining points and triples as in Section 7. Avoiding at most $\binom n2+\binom n3$ proper linear conditions works in any larger field satisfying the final test. Towers of quadratic extensions supply such fields at every allowed prime. For 6 one may use degrees 16 at both primes. For 15 use degrees 16 at 3 and 8 at 5.

## C. Orientation and formalization

### The case with no representation

There is still an integer comparison configuration when all offsets are set to zero. Keep its required lines and declare the unwanted transversal three-point lines to be bases. The relaxation argument of Section 7 gives the signs. Basis exchange follows independently of representability by the determinant exchange identity and the fact that each relaxed line has only three points (Spectrum.Exch). Every distinct pair extends to a basis. This argument also works at $N=1$ with the closed comparison, where the last two tests require both $\delta=0$ and $\delta\ne0$ of any representation.

### Formal statements

Spectrum.Main proves the finite case (q52), the 13-point empty case (q52_empty) and the complementary case (cofinite). The last statement gives a representation over every characteristic-zero DField supplied as a parameter and characterizes the positive characteristics by existence. Existence at characteristic zero follows by applying it to $\mathbb Q$, an instantiation made here in the text. The necessity argument is the written proof of Section A. The statements are formulated for the structure Mat3, which encodes a rank-three matroid by ordered bases, basis exchange and alternating three-term signs.

## D. Related work and reproducibility

### Characteristic spectra

The two implications between zero and infinite spectra are classical. Rado [Rad57] proved that a spectrum containing zero is cofinite, and Vámos [Vam75] that an infinite spectrum contains zero. Kahn [Kah82] realized every finite spectrum at rank three. These results are Propositions 6.8.2, 6.8.3 and 6.8.8 in Oxley [Oxl11], and [BGILPS, Proposition 2.5, p. 8] states both implications. Section A uses Theorems 1.1 and 3.4 of Bell et al. [BFKM].

Chen, Li and Wang [CLW, p. 1] recall connected rank-three realizations of the ordinary spectra and cite [BGILPS, Proposition 2.5] for the realizations by Kahn and Reid. Their Theorem 1.1 treats skew representations, and their Section 3 encodes words by cycles on the three sides of a triangle with independent variables. The cycles of Section 6 use the same principle on three concurrent lines, with addition over commutative fields.

By [BGILPS, Proposition 2.5] the rank-three examples of Reid for the cofinite sets are representable over every infinite field of an allowed characteristic, hence over the reals, so they are orientable. For the empty set the nine-point non-Pappus matroid is orientable, being a relaxation of the real Pappus configuration. Sections B and C give one construction for all finite and all cofinite sets, with an explicit number of points and a proof in Lean.

A Zenodo record by Z. He (DOI 10.5281/zenodo.25117620), registered on 12 December 2026, was removed on 18 December, and its text is not accessible. Its abstract remains available through DataCite (concept DOI 10.5281/zenodo.25117619). The abstract claims an answer to Question 5.2 for every finite set of primes using orientable matroids of rank six, obtained by lifting rank-three examples such as those of Kahn. It also describes a simple orientable rank-three matroid on thirteen points with spectrum $\{13\}$. Sections B and C realize every finite set by orientable matroids of rank three.

### Formal projects

The lean4human project EC56, FiniteCharacteristicSetsOfOrientableMatroids, asks for a computable classifier over a different matroid library. By the main theorem the answer is affirmative on every valid input. The project DA2C [L] uses the characteristic 103 example, and 8E03 concerns algebraic characteristics of doubled spikes. Section 8 describes the two trureturing examples.

### Structure of the verification

The file modules.txt orders the sources by dependency. The integer replay checks the gap identities and formal incidences for $1\le N\le300$. It tests the closed construction at every prime divisor, and both tests against zero and the primes through 23. Necessity for arbitrary representations follows from the telescoping identity. The replay also includes the separate certificates of Sections 2–7.

Sections 1–8 treat lifting, small configurations and single primes. Their classification and minimality statements use the external inputs named there. The proof in A–C uses none of them.

## 1. Three questions about one determinant

Place distinct labelled points in the projective plane. For each triple record whether its determinant vanishes. A strong realization preserves both answers. A single determinant can then play three roles. Its first variation detects failure to lift. Its value at the end of a construction forces a characteristic. Its sign, when consistent with the other signs, can orient the underlying matroid.

### A map of the results

For primes $p\ge 7$, an obstruction to lifting among the 163 superfigurations on at most ten points occurs precisely at

$$\{7,11,23,37\}.$$

The numbers of affected types are $5,7,8,1$, respectively. A type counts once if at least one realization fails. Section 2 specifies the scope of the list.

For Question 4.4 of Isham et al. [I], let $m(p)$ be the least number of points of a strong incidence scheme with an $\mathbb F_p$ point and empty characteristic-zero fibre. The absence of rational points alone would be insufficient. Sections 3 and 4 give small witnesses and a construction for any prime admitting $2\le B\le p-2$,

$$m(p)\le 2B+7+\lfloor\log_B p\rfloor.$$

For the rank question in Morales [M, Question 5.1], Sections 5 and 6 give a simple orientable rank-three matroid for each prime. It has a representation over a finite field and every representing field has characteristic $p$. The two smallest examples exhibited have eleven elements.

### Evidence and conventions

We distinguish statements proved for explicit data in Lean, consequences using a separate classification, and estimates by hand. All 105 modules compile in Lean 4.37.1 without Mathlib, and the main results have empty axiom dependencies. Two builds from an empty directory produced identical object files. leanchecker and nanoda accepted the exported declarations with no axioms permitted.

A point is a nonzero column up to scaling. A long line contains at least three marked points. In a superfiguration each point lies on at least three long lines. All logarithms carry their base when a floor is used.

## 2. The ten-point lifting boundary

### Theorem 1. A finite list and an infinite prime range

For a listed type $C$ and $p\ge7$ prime, take a strong realization over $\mathbb F_p$. Outside the four primes below every such realization lifts to $\mathbb Z/p^2\mathbb Z$. The exceptional indices are zero based in the ten-point part of the list.

$$\begin{array}{c|c|l}p&\text{types}&\text{indices}\\ \hline 7&5&32,78,91,146,147\\11&7&7,94,95,96,123,128,150\\23&8&0,79,80,87,90,93,104,133\\37&1&127\end{array}$$

### Detecting failure

Choose integer representatives $u_i$. Write each required zero determinant as $p r_t$ and let $J$ be their Jacobian with respect to all thirty entries. Replacing $u_i$ by $u_i+p v_i$ preserves the equations exactly when

$$Jv=-r\pmod p.$$

Higher terms contain $p^2$. Every previously nonzero determinant remains a unit. A row vector $w$ with $wJ=0$ and $wr\ne0$ modulo $p$ excludes a lift even with all representatives free to move. The companion data supply such rows for 21 realizations. The 263 dependent triples are ordered lexicographically within each realization.

### Certifying the complement

Fix a projective frame, express new intersections by double cross products and keep the required nonzero minors as guards. A residual equation with a unit partial derivative lifts by correcting that variable. The certificates also cover free charts, simultaneous equations, alternative charts and exceptional residues. For type 127 two charts allow exceptional prime factors above five in $\{37,43,139\}$ and $\{7,11,23,37,467\}$. Their intersection leaves only 37. The list theorem combines these local checks in LiftP.Main.

The count $1+1+10+151=163$ for sizes seven through ten belongs to the classification in [I], building on Betten and Glynn. Sink [S] treats the special case of ten lines with three points per line and three lines per point. The exhaustiveness of the list and the reduction from arbitrary configurations rest on that classification. A type with a nonliftable realization may still have another realization in characteristic zero.

## 3. Small schemes and their sizes

### Theorem 2. Witnesses for the primes from 7 through 97

For each of the 22 primes from 7 through 97 there is a strong scheme attaining the size displayed below. With the small-type classifications and reduction described here, these sizes are the minima.

$$\begin{array}{c|c|c} \text{prime range}&\text{witnesses}&m(p)\\ \hline 7\le p\le23&6&11\\29\le p\le97&16&12\end{array}$$

The upper bounds stand independently of the enumeration. The small cases $2,3,5$ have witnesses of sizes $7,9,10$. The lower bounds for 3 and 5 in the list use the field interpretation described below.

### A certificate one can check by hand

Send a frame to the three unit vectors and their sum. A point on a known line has representative $a+xb$ if it differs from $b$. Intersections of distinct lines introduce no division. Let $F_j$ be the remaining incidences. Each row supplies an identity $\sum_j U_j F_j=K\ne0$ in $\mathbb Z[x]$. For $p=23$ use $f=1+2x-x^2$ and $g=-1+x+2x^3$. Then

$$(21-6x+22x^2)f+(-25+11x)g=46.$$

Both polynomials vanish at 6 modulo 23. The identity excludes characteristic zero. In these 22 charts the only other possible prime factor is 2, whose prime plane has only seven points. Radix.Main proves the prime-field assertions. An extension field of characteristic two requires separate consideration.

### What the lower bounds use

Of the 163 types, 48 have empty characteristic-zero fibre and no prime-field realization for $p\ge7$. The other 115 have compatible local approximations at a prime $q$. The implication from such data to a characteristic-zero realization via the $q$-adic field is the explicit hypothesis QBridge in LiftP.Main.

A separate enumeration of 16,234 eleven-point superfigurations leaves 316 type and prime pairs with both properties. For $p=3,5,7,11,13,17,19,23$ their counts are $1,88,163,39,17,5,2,1$. Thus under the enumeration and reduction hypotheses $m(p)\ge12$ for $p\ge29$. The package contains the witnesses and their certificates.

## 4. A construction in base $-B$

### Theorem 3. Forcing the last incidence

Let $p$ be prime and $2\le B\le p-2$. Put $t=1+\lfloor\log_B p\rfloor$. Use the points at infinity in the horizontal, vertical and diagonal directions and the two rows $P_i=(i,0)$, $Q_i=(i,1)$ for $0\le i\le B$. The first two directions together with $P_0,Q_1$ form a frame. Successive diagonal and vertical intersections force both rows. The lines $P_1Q_B$ and $Q_1P_B$ meet the vertical axis at levels

$$a=-1/(B-1),\qquad z=B/(B-1).$$

Write $(-1)^{t-1}p$ in base $-B$ by taking a residue $d$ in $[0,B-1]$ and replacing $n$ by $(d-n)/B$ for $t-1$ steps. The leading digit lies in $[1,B]$. Starting at $(0,a)$, project alternately through $P_d$ and $Q_d$ to the opposite level, reading digits from the most significant end. The horizontal coordinate obeys

$$X\longmapsto -BX+(B+1)d.$$

Consequently each coordinate is $B+1$ times its signed prefix. Before the end the absolute prefixes are positive and less than $p$, and grow strictly at every second step. Prefixes on a common level have the same sign. This prevents collisions modulo $p$. The last step lands on the existing axis point in characteristic $p$. In normalized homogeneous coordinates the closing determinant is $\pm(B^2-1)p$. In any strong realization the grid and distinct levels rule out vanishing factors $B-1$ and $B+1$. Thus realization over a field is equivalent to $p=0$ there.

Counting the grid, directions, levels and $t-1$ new points gives $2B+7+\lfloor\log_B p\rfloor$. With $B=4$ the sizes for $1000003$ and $2^{31}-1$ are 24 and 30. Radix.Main gives a strict improvement on the Brylawski benchmark $2\lfloor\log_2(p+1)\rfloor+6$ for every prime except 5, where the exhibited bound ties at 10. It uses small witnesses and $B=2$ for large primes.

For $p\ge5$ there is also a formal bound $m(p)\lfloor\log_2\lfloor\log_2p\rfloor\rfloor\le8\lfloor\log_2p\rfloor$. Taking $B=\lfloor\log p/(\log\log p)^2\rfloor$ for sufficiently large $p$ gives, by hand, the asymptotic estimate

$m(p)\le (1+o(1))\frac{\log p}{\log\log p}.$

## 5. Orientability at fixed rank

### Theorem 4. Twelve explicit matroids

A representation over a field means that the bases are exactly the triples with nonzero determinant. To orient this support, give each ordered triple an alternating value $\chi$ in $\{-1,0,1\}$, nonzero precisely on bases. Write $[ab]=\chi(x,a,b)$ at a fixed $x$. The three products

$$[ab][cd],\qquad -[ac][bd],\qquad [ad][bc]$$

must either all vanish or include both signs. Reordering the four indices permutes the products up to a common sign. Repetitions follow from alternation. This reduces the finite test to increasing quadruples avoiding $x$.

$$\begin{array}{l|c|l}p&\text{elements}&\text{field size}\\ \hline 2,3,5&12&8,9,25\text{ respectively}\\7,11&11&p\\13,17,19,23,29,31,41&12&p\end{array}$$

For the first row use the extensions defined by $T^3-T-1$, $T^2-T-1$ and $T^2-T-4$ in that order. For $\mathbb F_{25}$ the data in configurations.json use $t^2+2t+4=0$. Sending the Lean generator $T$ to $2t$ identifies the two models since $(2t)^2-2t-4=4(t^2+2t+4)$ modulo 5. Each sign table has the required support and satisfies the sign axiom. The integer identities of Section 3 have $|K|=p$ for these orientable charts except at 11. There $K=22$ in absolute value. In characteristic two a closure becomes $(x+1)^3=0$. Substitution of $x=1$ destroys a required basis. The exclusion holds over extensions too. These are the small witnesses of SignP.Main.

### How far minimality goes

Assume the ten-point classification, its characteristic-zero analysis and the reduction to cores. Among the 48 empty types, a unit identity rules out 24. Of the remaining 24, signs exclude 23. For the last, the equation $2x(x-1)^3=0$ forces a zero column or characteristic two, where two columns become parallel. This external argument gives a rank-three lower bound of eleven, attained for 7 and 11.

In the separate eleven-point prime-field list, the sign test eliminates 314 of 316 pairs. Only the two eleven-point examples remain. The list covers prime fields. The minimum over all ranks asked for in [M] is open.

## 6. From a binary word to an orientation

### Theorem 5. Every prime at rank three

For each prime $p$ there is a simple orientable rank-three matroid $M_p$ of size $O(\log p)$ with a finite-field representation and characteristic set $\{p\}$. Its size is 29 for $p=2$. For odd primes, writing $s_2$ for the number of ones in binary, the size is

$$N=13+10(\lfloor\log_2 p\rfloor+s_2(p)-1)\le13+20\lfloor\log_2p\rfloor.$$

Take three lines through $O=(0,0,1)$ with other columns $(1,0,A)$, $(0,1,B)$ and $(1,1,C)$. Normalizing the directions in the quotient by $O$ shows that any representation satisfies $A+B=C$ exactly on dependent transversal triples.

### Encoding addition

Start with $v_0=0,v_1=1$ and read the remaining bits of $p$ by doubling and adding one as needed. For $p=2$ copy one before the addition. On the first line place $A_i^-=T_i$ and $A_i^+=T_i+D+v_i$. Write $d_i=A_i^+-A_i^-$. Use independent parameters over the prime field, including a fresh starting value $R$ for each cycle.

A step $(u,v)$ takes $B_s$ to $C_s=B_s+A_u$ and then $B_{s+1}=C_s-A_v$. For $v_k=v_i+v_j$, start at $R$ and close after the steps

$$(i^+,k^+),\quad(j^+,0^+),\quad(k^-,i^-),\quad(0^-,j^-).$$

Summing gives $d_i+d_j=d_k+d_0$. A two-step cycle $(i^+,k^+),(k^-,i^-)$ equates gaps. Use it to identify the final gap with $d_0$. For indices 1 and 0 require the last incidence to fail instead. Thus $\delta=d_1-d_0\ne0$ and induction gives $d_i-d_0=v_i\delta$. The final equality forces $p\delta=0$.

For odd $p$ the number $L$ of additions is $\lfloor\log_2p\rfloor+s_2(p)-1$. The three lines contribute $2(L+2),4L+4,4L+4$ points apart from $O$, proving the count. The extra copy and equality for 2 cost six points.

## 7. Existence, signs and scope

### Realizing the pattern

Choose the parameters and 1 linearly independent in a sufficiently large finite extension. Alternatively avoid the nontrivial affine equations for pair collisions and extra dependent triples. Each excludes at most a fraction $1/q$ of parameter choices in a field of order $q$. Thus $q>\binom N2+\binom N3$ suffices in characteristic $p$. SignP.Main gives a field of order $p^{2^k}$ for some $k$, and the prime field itself for $p\ge2^{28}$. For example $p=2752513$ gives 253 points and the sum of binomial coefficients is 2699004.

To see the orientation, set the offsets $v_i$ to zero in an auxiliary integer model while separating the independent parameters. For odd primes the relevant parameter coefficients have magnitude at most two. For 2 the copy makes the indices of the addition distinct. In $C-B-A$ the tag coefficients sum to zero and none exceeds one, so if all are even they vanish. The remaining parameter coefficients have magnitude at most one. Thus a required dependence persists in the auxiliary model.

A new transversal dependence in that model is a three-point line, hence a circuit-hyperplane. Relax these triples individually. In a sign relation involving a changed triple with distinct indices, the other two products already have opposite nonzero signs. An alternating choice for the new basis preserves the axiom. This yields an orientation without requiring a real representation of the final matroid.

### External reductions and next questions

To reduce to cores one removes points on at most two long lines. Reconstruction uses a free column, a line parameter or the intersection of two distinct lines. The product of required nonzero minors must survive reconstruction. In a primitive one-equation chart, a factor vanishing at the given point cannot divide this product over the rationals, by the primitive polynomial lemma. The separate eleven-point computation also uses elimination and height arguments in 493 two-equation cases.

The explicit upper bounds of Section 4 are proved in Lean for every prime in their range. The next questions are exact values beyond 97 and general lower bounds for orientable matroids.

## 8. Attribution and verification

The benchmark in Section 4 is the construction of Gordon and Brylawski [Bry82] as presented in [C, Definition 17 and Proposition 19]. Bell, Funk, Kim and Mayhew [BFKM] consider the smallest positive characteristic of a representation, which can also be defined for matroids representable in characteristic zero. Their parameter differs from the size minimized here.

Morales [M] asks both for the smallest example and for existence at rank three. The trureturing development [T] gives a 19-element rank-three example in characteristic 103. The lean4human project [L] uses that result. The separate MoralesTwelveElement development concerns a twelve-element rank-six example in characteristic two. The present paper gives simple orientable rank-three realizations of all finite and cofinite prime sets, including the empty set, together with a 12-element witness in characteristic 13, the ten-point prime-field classification and an axiom-free Lean 4.37.1 formalization in 105 modules (26 December 2026). At rank three the 19-element example in characteristic 103 [T] and the 13-element example in characteristic 13 in the abstract of Z. He came earlier in December 2026.

The companion verifier reconstructs the affine inconsistency tests, recomputes the finite-field determinants and checks the sign tables. It evaluates the polynomial identities at more integer arguments than their computed degree bounds. The general implications, including the full prime range, are proved in Lean.

### References

[BFKM] J. Bell, D. Funk, B. D. Kim and D. Mayhew. Effective versions of two theorems of Rado. arXiv:1802.10262.

[BGILPS] K. Bérczi, B. Gehér, A. Imolay, L. Lovász, C. Padró and T. Schwarcz. Interaction between skew-representability, tensor products, extension properties, and rank inequalities. arXiv:2507.10709v2.

[Bry82] T. Brylawski. Finite prime-field characteristic sets for planar configurations. Linear Algebra and its Applications 46 (1982), 155–176.

[C] D. Cartwright and D. Varghese. Characteristic sets of matroids. arXiv:2212.00095.

[CLW] Y. Chen, A. Li and S. Wang. Skew characteristic sets of matroids. arXiv:2612.26370v1.

[I] K. Isham, N. Kaplan, S. Kimport, R. Lawrence, L. Peilen and M. Weinreich. Configurations of 10 points and their incidence varieties. arXiv:2507.09829. Data repository kcisham33/ClassifyingCollections10Points.

[Kah82] J. Kahn. Characteristic sets of matroids. Journal of the London Mathematical Society (2) 26 (1982), 207–217.

[L] lean4human. MoralesRankThreeOrientableMatroid. GitHub project L4H-20261210-205836-DA2C.

[M] S. Morales. Orientable matroids representable only in characteristic $p$. arXiv:2612.14131.

[Oxl11] J. Oxley. Matroid Theory, second edition. Oxford University Press, 2011.

[Rad57] R. Rado. Note on independence functions. Proceedings of the London Mathematical Society (3) 7 (1957), 300–320.

[S] E. Sink. Line configurations and K3 surfaces. arXiv:2312.07542.

[T] The Omega Institute. trureturing, modules MoralesRankThree and MoralesTwelveElement in the matroid library. GitHub repository the-omega-institute/trureturing.

[Vam75] P. Vámos. A necessary and sufficient condition for a matroid to be linear. In Möbius Algebras, Proceedings of the 1971 conference at the University of Waterloo, 1975.
