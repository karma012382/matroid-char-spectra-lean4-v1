import LiftP.Ring
set_option genInjectivity false
set_option genCtorIdx false
namespace LiftP
open DesignKit

structure Op (A : Type) where
  add : A → A → A
  mul : A → A → A
  neg : A → A

def Op.sub {A : Type} (o : Op A) (a b : A) : A := o.add a (o.neg b)

def CR.op {R : Type} (S : CR R) : Op R := ⟨S.add, S.mul, S.neg⟩

def eop : Op E := ⟨E.add, E.mul, E.neg⟩

structure V3 (A : Type) where
  x : A
  y : A
  z : A

structure M3 (A : Type) where
  r1 : V3 A
  r2 : V3 A
  r3 : V3 A

section
variable {A : Type} (o : Op A)

def vadd (u v : V3 A) : V3 A := ⟨o.add u.x v.x, o.add u.y v.y, o.add u.z v.z⟩
def vsub (u v : V3 A) : V3 A := ⟨o.sub u.x v.x, o.sub u.y v.y, o.sub u.z v.z⟩
def smul (c : A) (u : V3 A) : V3 A := ⟨o.mul c u.x, o.mul c u.y, o.mul c u.z⟩
def dot (u v : V3 A) : A := o.add (o.add (o.mul u.x v.x) (o.mul u.y v.y)) (o.mul u.z v.z)
def cross (u v : V3 A) : V3 A :=
  ⟨o.sub (o.mul u.y v.z) (o.mul u.z v.y), o.sub (o.mul u.z v.x) (o.mul u.x v.z),
   o.sub (o.mul u.x v.y) (o.mul u.y v.x)⟩
def det3 (u v w : V3 A) : A := dot o u (cross o v w)
def mulMV (M : M3 A) (v : V3 A) : V3 A := ⟨dot o M.r1 v, dot o M.r2 v, dot o M.r3 v⟩
def detM (M : M3 A) : A := det3 o M.r1 M.r2 M.r3
def colM (c1 c2 c3 : V3 A) : M3 A := ⟨⟨c1.x, c2.x, c3.x⟩, ⟨c1.y, c2.y, c3.y⟩, ⟨c1.z, c2.z, c3.z⟩⟩

def adjM (M : M3 A) : M3 A := colM (cross o M.r2 M.r3) (cross o M.r3 M.r1) (cross o M.r1 M.r2)
end

theorem V3.ext' {A : Type} {u v : V3 A} (hx : u.x = v.x) (hy : u.y = v.y) (hz : u.z = v.z) :
    u = v := by
  cases u; cases v; cases hx; cases hy; cases hz; rfl

def vE (i : Nat) : V3 E := ⟨.v (3*i), .v (3*i+1), .v (3*i+2)⟩
def mE (i : Nat) : M3 E := ⟨vE i, vE (i+1), vE (i+2)⟩

def flatV {R : Type} : List (V3 R) → List R
  | [] => []
  | u :: l => u.x :: u.y :: u.z :: flatV l

def flat2 {R : Type} : List (V3 R) → List R → List R
  | [], ss => ss
  | u :: l, ss => u.x :: u.y :: u.z :: flat2 l ss

section
variable {R : Type} (S : CR R)

def envV (l : List (V3 R)) : Nat → R := envR S.zero (flatV l)

theorem cramer (a b c x : V3 R) :
    smul S.op (det3 S.op a b c) x
      = vadd S.op (vadd S.op (smul S.op (det3 S.op x b c) a) (smul S.op (det3 S.op a x c) b))
          (smul S.op (det3 S.op a b x) c) :=
  V3.ext'
    (ringR S (envV S [a, b, c, x]) (smul eop (det3 eop (vE 0) (vE 1) (vE 2)) (vE 3)).x
      (vadd eop (vadd eop (smul eop (det3 eop (vE 3) (vE 1) (vE 2)) (vE 0))
        (smul eop (det3 eop (vE 0) (vE 3) (vE 2)) (vE 1))) (smul eop (det3 eop (vE 0) (vE 1) (vE 3)) (vE 2))).x
      (by decide +kernel))
    (ringR S (envV S [a, b, c, x]) (smul eop (det3 eop (vE 0) (vE 1) (vE 2)) (vE 3)).y
      (vadd eop (vadd eop (smul eop (det3 eop (vE 3) (vE 1) (vE 2)) (vE 0))
        (smul eop (det3 eop (vE 0) (vE 3) (vE 2)) (vE 1))) (smul eop (det3 eop (vE 0) (vE 1) (vE 3)) (vE 2))).y
      (by decide +kernel))
    (ringR S (envV S [a, b, c, x]) (smul eop (det3 eop (vE 0) (vE 1) (vE 2)) (vE 3)).z
      (vadd eop (vadd eop (smul eop (det3 eop (vE 3) (vE 1) (vE 2)) (vE 0))
        (smul eop (det3 eop (vE 0) (vE 3) (vE 2)) (vE 1))) (smul eop (det3 eop (vE 0) (vE 1) (vE 3)) (vE 2))).z
      (by decide +kernel))

theorem cc  (a : V3 R) (b : V3 R) (c : V3 R) (d : V3 R)  :
    cross S.op (cross S.op a b) (cross S.op c d) = vsub S.op (smul S.op (det3 S.op a b d) c) (smul S.op (det3 S.op a b c) d) :=
  V3.ext'
    (ringR S (envR S.zero (flat2 [a, b, c, d] [])) (cross eop (cross eop (vE 0) (vE 1)) (cross eop (vE 2) (vE 3))).x (vsub eop (smul eop (det3 eop (vE 0) (vE 1) (vE 3)) (vE 2)) (smul eop (det3 eop (vE 0) (vE 1) (vE 2)) (vE 3))).x (by decide +kernel))
    (ringR S (envR S.zero (flat2 [a, b, c, d] [])) (cross eop (cross eop (vE 0) (vE 1)) (cross eop (vE 2) (vE 3))).y (vsub eop (smul eop (det3 eop (vE 0) (vE 1) (vE 3)) (vE 2)) (smul eop (det3 eop (vE 0) (vE 1) (vE 2)) (vE 3))).y (by decide +kernel))
    (ringR S (envR S.zero (flat2 [a, b, c, d] [])) (cross eop (cross eop (vE 0) (vE 1)) (cross eop (vE 2) (vE 3))).z (vsub eop (smul eop (det3 eop (vE 0) (vE 1) (vE 3)) (vE 2)) (smul eop (det3 eop (vE 0) (vE 1) (vE 2)) (vE 3))).z (by decide +kernel))

theorem ccX  (a : V3 R) (b : V3 R) (c : V3 R) (d : V3 R) (X : V3 R)  :
    cross S.op (cross S.op (cross S.op a b) (cross S.op c d)) X = vsub S.op (smul S.op (det3 S.op a b X) (cross S.op c d)) (smul S.op (det3 S.op c d X) (cross S.op a b)) :=
  V3.ext'
    (ringR S (envR S.zero (flat2 [a, b, c, d, X] [])) (cross eop (cross eop (cross eop (vE 0) (vE 1)) (cross eop (vE 2) (vE 3))) (vE 4)).x (vsub eop (smul eop (det3 eop (vE 0) (vE 1) (vE 4)) (cross eop (vE 2) (vE 3))) (smul eop (det3 eop (vE 2) (vE 3) (vE 4)) (cross eop (vE 0) (vE 1)))).x (by decide +kernel))
    (ringR S (envR S.zero (flat2 [a, b, c, d, X] [])) (cross eop (cross eop (cross eop (vE 0) (vE 1)) (cross eop (vE 2) (vE 3))) (vE 4)).y (vsub eop (smul eop (det3 eop (vE 0) (vE 1) (vE 4)) (cross eop (vE 2) (vE 3))) (smul eop (det3 eop (vE 2) (vE 3) (vE 4)) (cross eop (vE 0) (vE 1)))).y (by decide +kernel))
    (ringR S (envR S.zero (flat2 [a, b, c, d, X] [])) (cross eop (cross eop (cross eop (vE 0) (vE 1)) (cross eop (vE 2) (vE 3))) (vE 4)).z (vsub eop (smul eop (det3 eop (vE 0) (vE 1) (vE 4)) (cross eop (vE 2) (vE 3))) (smul eop (det3 eop (vE 2) (vE 3) (vE 4)) (cross eop (vE 0) (vE 1)))).z (by decide +kernel))

theorem detW1  (a : V3 R) (b : V3 R) (c : V3 R) (d : V3 R) (e : V3 R)  :
    det3 S.op (cross S.op (cross S.op a b) (cross S.op c d)) d e = S.op.mul (det3 S.op a b d) (det3 S.op c d e) :=
  ringR S (envR S.zero (flat2 [a, b, c, d, e] [])) (det3 eop (cross eop (cross eop (vE 0) (vE 1)) (cross eop (vE 2) (vE 3))) (vE 3) (vE 4)) (eop.mul (det3 eop (vE 0) (vE 1) (vE 3)) (det3 eop (vE 2) (vE 3) (vE 4))) (by decide +kernel)

theorem detW2  (a : V3 R) (b : V3 R) (c : V3 R) (d : V3 R) (e : V3 R)  :
    det3 S.op c (cross S.op (cross S.op a b) (cross S.op c d)) e = S.op.neg (S.op.mul (det3 S.op a b c) (det3 S.op c d e)) :=
  ringR S (envR S.zero (flat2 [a, b, c, d, e] [])) (det3 eop (vE 2) (cross eop (cross eop (vE 0) (vE 1)) (cross eop (vE 2) (vE 3))) (vE 4)) (eop.neg (eop.mul (det3 eop (vE 0) (vE 1) (vE 2)) (det3 eop (vE 2) (vE 3) (vE 4)))) (by decide +kernel)

theorem det_smul  (u : V3 R) (v : V3 R) (w : V3 R) (al : R) (be : R) (ga : R) :
    det3 S.op (smul S.op al u) (smul S.op be v) (smul S.op ga w) = S.op.mul (S.op.mul (S.op.mul al be) ga) (det3 S.op u v w) :=
  ringR S (envR S.zero (flat2 [u, v, w] [al, be, ga])) (det3 eop (smul eop (E.v 9) (vE 0)) (smul eop (E.v 10) (vE 1)) (smul eop (E.v 11) (vE 2))) (eop.mul (eop.mul (eop.mul (E.v 9) (E.v 10)) (E.v 11)) (det3 eop (vE 0) (vE 1) (vE 2))) (by decide +kernel)

theorem cross_smul  (u : V3 R) (v : V3 R) (al : R) (be : R) :
    cross S.op (smul S.op al u) (smul S.op be v) = smul S.op (S.op.mul al be) (cross S.op u v) :=
  V3.ext'
    (ringR S (envR S.zero (flat2 [u, v] [al, be])) (cross eop (smul eop (E.v 6) (vE 0)) (smul eop (E.v 7) (vE 1))).x (smul eop (eop.mul (E.v 6) (E.v 7)) (cross eop (vE 0) (vE 1))).x (by decide +kernel))
    (ringR S (envR S.zero (flat2 [u, v] [al, be])) (cross eop (smul eop (E.v 6) (vE 0)) (smul eop (E.v 7) (vE 1))).y (smul eop (eop.mul (E.v 6) (E.v 7)) (cross eop (vE 0) (vE 1))).y (by decide +kernel))
    (ringR S (envR S.zero (flat2 [u, v] [al, be])) (cross eop (smul eop (E.v 6) (vE 0)) (smul eop (E.v 7) (vE 1))).z (smul eop (eop.mul (E.v 6) (E.v 7)) (cross eop (vE 0) (vE 1))).z (by decide +kernel))

theorem det_swap12  (u : V3 R) (v : V3 R) (w : V3 R)  :
    det3 S.op v u w = S.op.neg (det3 S.op u v w) :=
  ringR S (envR S.zero (flat2 [u, v, w] [])) (det3 eop (vE 1) (vE 0) (vE 2)) (eop.neg (det3 eop (vE 0) (vE 1) (vE 2))) (by decide +kernel)

theorem det_swap23  (u : V3 R) (v : V3 R) (w : V3 R)  :
    det3 S.op u w v = S.op.neg (det3 S.op u v w) :=
  ringR S (envR S.zero (flat2 [u, v, w] [])) (det3 eop (vE 0) (vE 2) (vE 1)) (eop.neg (det3 eop (vE 0) (vE 1) (vE 2))) (by decide +kernel)

theorem det_cyc  (u : V3 R) (v : V3 R) (w : V3 R)  :
    det3 S.op v w u = det3 S.op u v w :=
  ringR S (envR S.zero (flat2 [u, v, w] [])) (det3 eop (vE 1) (vE 2) (vE 0)) (det3 eop (vE 0) (vE 1) (vE 2)) (by decide +kernel)

theorem det_mul (M : M3 R) (u : V3 R) (v : V3 R) (w : V3 R)  :
    det3 S.op (mulMV S.op M u) (mulMV S.op M v) (mulMV S.op M w) = S.op.mul (detM S.op M) (det3 S.op u v w) :=
  ringR S (envR S.zero (flat2 [M.r1, M.r2, M.r3, u, v, w] [])) (det3 eop (mulMV eop (mE 0) (vE 3)) (mulMV eop (mE 0) (vE 4)) (mulMV eop (mE 0) (vE 5))) (eop.mul (detM eop (mE 0)) (det3 eop (vE 3) (vE 4) (vE 5))) (by decide +kernel)

theorem adj_mul (M : M3 R) (v : V3 R)  :
    mulMV S.op (adjM S.op M) (mulMV S.op M v) = smul S.op (detM S.op M) v :=
  V3.ext'
    (ringR S (envR S.zero (flat2 [M.r1, M.r2, M.r3, v] [])) (mulMV eop (adjM eop (mE 0)) (mulMV eop (mE 0) (vE 3))).x (smul eop (detM eop (mE 0)) (vE 3)).x (by decide +kernel))
    (ringR S (envR S.zero (flat2 [M.r1, M.r2, M.r3, v] [])) (mulMV eop (adjM eop (mE 0)) (mulMV eop (mE 0) (vE 3))).y (smul eop (detM eop (mE 0)) (vE 3)).y (by decide +kernel))
    (ringR S (envR S.zero (flat2 [M.r1, M.r2, M.r3, v] [])) (mulMV eop (adjM eop (mE 0)) (mulMV eop (mE 0) (vE 3))).z (smul eop (detM eop (mE 0)) (vE 3)).z (by decide +kernel))

theorem mul_adj (M : M3 R) (v : V3 R)  :
    mulMV S.op M (mulMV S.op (adjM S.op M) v) = smul S.op (detM S.op M) v :=
  V3.ext'
    (ringR S (envR S.zero (flat2 [M.r1, M.r2, M.r3, v] [])) (mulMV eop (mE 0) (mulMV eop (adjM eop (mE 0)) (vE 3))).x (smul eop (detM eop (mE 0)) (vE 3)).x (by decide +kernel))
    (ringR S (envR S.zero (flat2 [M.r1, M.r2, M.r3, v] [])) (mulMV eop (mE 0) (mulMV eop (adjM eop (mE 0)) (vE 3))).y (smul eop (detM eop (mE 0)) (vE 3)).y (by decide +kernel))
    (ringR S (envR S.zero (flat2 [M.r1, M.r2, M.r3, v] [])) (mulMV eop (mE 0) (mulMV eop (adjM eop (mE 0)) (vE 3))).z (smul eop (detM eop (mE 0)) (vE 3)).z (by decide +kernel))

theorem det_adj (M : M3 R)   :
    detM S.op (adjM S.op M) = S.op.mul (detM S.op M) (detM S.op M) :=
  ringR S (envR S.zero (flat2 [M.r1, M.r2, M.r3] [])) (detM eop (adjM eop (mE 0))) (eop.mul (detM eop (mE 0)) (detM eop (mE 0))) (by decide +kernel)

theorem mulMV_smul (M : M3 R) (v : V3 R) (c : R) :
    mulMV S.op M (smul S.op c v) = smul S.op c (mulMV S.op M v) :=
  V3.ext'
    (ringR S (envR S.zero (flat2 [M.r1, M.r2, M.r3, v] [c])) (mulMV eop (mE 0) (smul eop (E.v 12) (vE 3))).x (smul eop (E.v 12) (mulMV eop (mE 0) (vE 3))).x (by decide +kernel))
    (ringR S (envR S.zero (flat2 [M.r1, M.r2, M.r3, v] [c])) (mulMV eop (mE 0) (smul eop (E.v 12) (vE 3))).y (smul eop (E.v 12) (mulMV eop (mE 0) (vE 3))).y (by decide +kernel))
    (ringR S (envR S.zero (flat2 [M.r1, M.r2, M.r3, v] [c])) (mulMV eop (mE 0) (smul eop (E.v 12) (vE 3))).z (smul eop (E.v 12) (mulMV eop (mE 0) (vE 3))).z (by decide +kernel))

theorem colM_apply  (c1 : V3 R) (c2 : V3 R) (c3 : V3 R) (v : V3 R)  :
    mulMV S.op (colM c1 c2 c3) v = vadd S.op (vadd S.op (smul S.op v.x c1) (smul S.op v.y c2)) (smul S.op v.z c3) :=
  V3.ext'
    (ringR S (envR S.zero (flat2 [c1, c2, c3, v] [])) (mulMV eop (colM (vE 0) (vE 1) (vE 2)) (vE 3)).x (vadd eop (vadd eop (smul eop (vE 3).x (vE 0)) (smul eop (vE 3).y (vE 1))) (smul eop (vE 3).z (vE 2))).x (by decide +kernel))
    (ringR S (envR S.zero (flat2 [c1, c2, c3, v] [])) (mulMV eop (colM (vE 0) (vE 1) (vE 2)) (vE 3)).y (vadd eop (vadd eop (smul eop (vE 3).x (vE 0)) (smul eop (vE 3).y (vE 1))) (smul eop (vE 3).z (vE 2))).y (by decide +kernel))
    (ringR S (envR S.zero (flat2 [c1, c2, c3, v] [])) (mulMV eop (colM (vE 0) (vE 1) (vE 2)) (vE 3)).z (vadd eop (vadd eop (smul eop (vE 3).x (vE 0)) (smul eop (vE 3).y (vE 1))) (smul eop (vE 3).z (vE 2))).z (by decide +kernel))

theorem det_colM  (c1 : V3 R) (c2 : V3 R) (c3 : V3 R)  :
    detM S.op (colM c1 c2 c3) = det3 S.op c1 c2 c3 :=
  ringR S (envR S.zero (flat2 [c1, c2, c3] [])) (detM eop (colM (vE 0) (vE 1) (vE 2))) (det3 eop (vE 0) (vE 1) (vE 2)) (by decide +kernel)

theorem smul_smul  (u : V3 R) (al : R) (be : R) :
    smul S.op al (smul S.op be u) = smul S.op (S.op.mul al be) u :=
  V3.ext'
    (ringR S (envR S.zero (flat2 [u] [al, be])) (smul eop (E.v 3) (smul eop (E.v 4) (vE 0))).x (smul eop (eop.mul (E.v 3) (E.v 4)) (vE 0)).x (by decide +kernel))
    (ringR S (envR S.zero (flat2 [u] [al, be])) (smul eop (E.v 3) (smul eop (E.v 4) (vE 0))).y (smul eop (eop.mul (E.v 3) (E.v 4)) (vE 0)).y (by decide +kernel))
    (ringR S (envR S.zero (flat2 [u] [al, be])) (smul eop (E.v 3) (smul eop (E.v 4) (vE 0))).z (smul eop (eop.mul (E.v 3) (E.v 4)) (vE 0)).z (by decide +kernel))

theorem det_lin1  (u : V3 R) (v : V3 R) (w : V3 R) (e : V3 R) (s1 : R) (s2 : R) (s3 : R) :
    det3 S.op (vadd S.op (vadd S.op (smul S.op s1 u) (smul S.op s2 v)) (smul S.op s3 w)) v e = S.op.add (S.op.mul s1 (det3 S.op u v e)) (S.op.mul s3 (det3 S.op w v e)) :=
  ringR S (envR S.zero (flat2 [u, v, w, e] [s1, s2, s3])) (det3 eop (vadd eop (vadd eop (smul eop (E.v 12) (vE 0)) (smul eop (E.v 13) (vE 1))) (smul eop (E.v 14) (vE 2))) (vE 1) (vE 3)) (eop.add (eop.mul (E.v 12) (det3 eop (vE 0) (vE 1) (vE 3))) (eop.mul (E.v 14) (det3 eop (vE 2) (vE 1) (vE 3)))) (by decide +kernel)

theorem det_lin2  (u : V3 R) (v : V3 R) (w : V3 R) (e : V3 R) (s1 : R) (s2 : R) (s3 : R) :
    det3 S.op u (vadd S.op (vadd S.op (smul S.op s1 u) (smul S.op s2 v)) (smul S.op s3 w)) e = S.op.add (S.op.mul s2 (det3 S.op u v e)) (S.op.mul s3 (det3 S.op u w e)) :=
  ringR S (envR S.zero (flat2 [u, v, w, e] [s1, s2, s3])) (det3 eop (vE 0) (vadd eop (vadd eop (smul eop (E.v 12) (vE 0)) (smul eop (E.v 13) (vE 1))) (smul eop (E.v 14) (vE 2))) (vE 3)) (eop.add (eop.mul (E.v 13) (det3 eop (vE 0) (vE 1) (vE 3))) (eop.mul (E.v 14) (det3 eop (vE 0) (vE 2) (vE 3)))) (by decide +kernel)

end
end LiftP
