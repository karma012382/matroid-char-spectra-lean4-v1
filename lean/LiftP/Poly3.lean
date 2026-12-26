import LiftP.Res
set_option genInjectivity false
set_option genCtorIdx false
namespace LiftP
open DesignKit

structure Mo where
  a : Nat
  b : Nat
  c : Nat

inductive Cmp where
  | lt
  | eq
  | gt

def Cmp.isEq : Cmp → Bool
  | .lt => false
  | .eq => true
  | .gt => false

def cmpN (x y : Nat) : Cmp :=
  match Nat.blt x y with
  | true => Cmp.lt
  | false => match Nat.beq x y with
    | true => Cmp.eq
    | false => Cmp.gt

def cmpMo (m n : Mo) : Cmp :=
  match cmpN m.a n.a with
  | Cmp.lt => Cmp.lt
  | Cmp.gt => Cmp.gt
  | Cmp.eq => match cmpN m.b n.b with
    | Cmp.lt => Cmp.lt
    | Cmp.gt => Cmp.gt
    | Cmp.eq => cmpN m.c n.c

def isZ : Int → Bool
  | .ofNat 0 => true
  | .ofNat (_+1) => false
  | .negSucc _ => false

abbrev Pol := List (Mo × Int)

def addZ (m : Mo) (s : Int) (r : Pol) : Bool → Pol
  | true => r
  | false => (m, s) :: r

def addC (x : Mo × Int) (rec : Pol → Pol) (y : Mo × Int) (ys : Pol) : Cmp → Pol → Pol
  | .gt, _ => x :: rec (y :: ys)
  | .lt, r => y :: r
  | .eq, _ => addZ x.1 (Int.add x.2 y.2) (rec ys) (isZ (Int.add x.2 y.2))

def addA (x : Mo × Int) (xs : Pol) (rec : Pol → Pol) : Pol → Pol
  | [] => x :: xs
  | y :: ys => addC x rec y ys (cmpMo x.1 y.1) (addA x xs rec ys)

def addP : Pol → Pol → Pol
  | [], q => q
  | x :: xs, q => addA x xs (addP xs) q

def moMul (m n : Mo) : Mo := ⟨Nat.add m.a n.a, Nat.add m.b n.b, Nat.add m.c n.c⟩

def mulT (m : Mo) (c : Int) : Pol → Pol
  | [] => []
  | x :: p => (moMul m x.1, Int.mul c x.2) :: mulT m c p

def mulP : Pol → Pol → Pol
  | [], _ => []
  | x :: p, q => addP (mulT x.1 x.2 q) (mulP p q)

def negP : Pol → Pol
  | [] => []
  | x :: p => (x.1, Int.neg x.2) :: negP p

def subP (p q : Pol) : Pol := addP p (negP q)

def cstZ (n : Int) : Bool → Pol
  | true => []
  | false => [(⟨0, 0, 0⟩, n)]
def cst (n : Int) : Pol := cstZ n (isZ n)

def var : Nat → Pol
  | 0 => [(⟨1, 0, 0⟩, 1)]
  | 1 => [(⟨0, 1, 0⟩, 1)]
  | _ => [(⟨0, 0, 1⟩, 1)]

def polOp : Op Pol := ⟨addP, mulP, negP⟩

def isNilB : Pol → Bool
  | [] => true
  | _ :: _ => false

def eqB (p q : Pol) : Bool := isNilB (subP p q)

def dA : Pol → Pol
  | [] => []
  | x :: p => match x.1.a with
    | 0 => dA p
    | k+1 => (⟨k, x.1.b, x.1.c⟩, Int.mul x.2 (Int.ofNat (k+1))) :: dA p
def dB : Pol → Pol
  | [] => []
  | x :: p => match x.1.b with
    | 0 => dB p
    | k+1 => (⟨x.1.a, k, x.1.c⟩, Int.mul x.2 (Int.ofNat (k+1))) :: dB p
def dC : Pol → Pol
  | [] => []
  | x :: p => match x.1.c with
    | 0 => dC p
    | k+1 => (⟨x.1.a, x.1.b, k⟩, Int.mul x.2 (Int.ofNat (k+1))) :: dC p
def dP : Nat → Pol → Pol
  | 0 => dA
  | 1 => dB
  | _ => dC

def powI (x : Int) : Nat → Int
  | 0 => 1
  | n+1 => Int.mul (powI x n) x

structure Env (R : Type) where
  x : R
  y : R
  z : R

section
variable {R : Type} (S : CR R)

def pw (x : R) : Nat → R
  | 0 => S.one
  | n+1 => S.mul (pw x n) x

def evMo (e : Env R) (m : Mo) : R := S.mul (S.mul (pw S e.x m.a) (pw S e.y m.b)) (pw S e.z m.c)

def evP (e : Env R) : Pol → R
  | [] => S.zero
  | x :: p => S.add (S.mul (S.ofInt x.2) (evMo S e x.1)) (evP e p)

theorem evP_nil (e : Env R) : evP S e [] = S.zero := rfl
theorem evP_cons (e : Env R) (x : Mo × Int) (p : Pol) :
    evP S e (x :: p) = S.add (S.mul (S.ofInt x.2) (evMo S e x.1)) (evP S e p) := rfl

theorem pw_add (x : R) (a : Nat) : ∀ b, pw S x (Nat.add a b) = S.mul (pw S x a) (pw S x b)
  | 0 => (S.mul_one _).symm
  | b+1 => by
    show S.mul (pw S x (Nat.add a b)) x = S.mul (pw S x a) (S.mul (pw S x b) x)
    rw [pw_add x a b, S.mul_assoc]

theorem evMo_mul (e : Env R) (m n : Mo) :
    evMo S e (moMul m n) = S.mul (evMo S e m) (evMo S e n) := by
  show S.mul (S.mul (pw S e.x (Nat.add m.a n.a)) (pw S e.y (Nat.add m.b n.b))) (pw S e.z (Nat.add m.c n.c)) = _
  rw [pw_add, pw_add, pw_add]
  exact ringR S (envR S.zero [pw S e.x m.a, pw S e.x n.a, pw S e.y m.b, pw S e.y n.b, pw S e.z m.c, pw S e.z n.c])
    (eop.mul (eop.mul (eop.mul (.v 0) (.v 1)) (eop.mul (.v 2) (.v 3))) (eop.mul (.v 4) (.v 5)))
    (eop.mul (eop.mul (eop.mul (.v 0) (.v 2)) (.v 4)) (eop.mul (eop.mul (.v 1) (.v 3)) (.v 5))) (by decide +kernel)

theorem Cmp.lt_ne_eq : Cmp.lt ≠ Cmp.eq := fun h => absurd (congrArg Cmp.isEq h) (by decide)
theorem Cmp.gt_ne_eq : Cmp.gt ≠ Cmp.eq := fun h => absurd (congrArg Cmp.isEq h) (by decide)

theorem cmpN_eq {x y : Nat} (h : cmpN x y = Cmp.eq) : x = y := by
  unfold cmpN at h
  revert h
  cases hb : Nat.blt x y with
  | true => intro h; exact absurd h Cmp.lt_ne_eq
  | false =>
    cases he : Nat.beq x y with
    | true => intro _; exact Nat.eq_of_beq_eq_true he
    | false => intro h; exact absurd h Cmp.gt_ne_eq

theorem cmpMo_eq {m n : Mo} (h : cmpMo m n = Cmp.eq) : m = n := by
  cases m with
  | mk a b c =>
  cases n with
  | mk a' b' c' =>
  unfold cmpMo at h
  revert h
  cases h1 : cmpN a a' with
  | lt => intro h; exact absurd h Cmp.lt_ne_eq
  | gt => intro h; exact absurd h Cmp.gt_ne_eq
  | eq =>
    cases h2 : cmpN b b' with
    | lt => intro h; exact absurd h Cmp.lt_ne_eq
    | gt => intro h; exact absurd h Cmp.gt_ne_eq
    | eq =>
      intro h3
      have e1 : a = a' := cmpN_eq h1
      have e2 : b = b' := cmpN_eq h2
      have e3 : c = c' := cmpN_eq (x := c) (y := c') h3
      subst e1; subst e2; subst e3; rfl

theorem false_ne_true' : false ≠ true := fun h => Bool.noConfusion h

theorem isZ_eq : ∀ {c : Int}, isZ c = true → c = 0
  | .ofNat 0, _ => rfl
  | .ofNat (_+1), h => absurd h false_ne_true'
  | .negSucc _, h => absurd h false_ne_true'

theorem r_addA1 (a b c : R) : S.add a (S.add b c) = S.add (S.add a b) c := (S.add_assoc a b c).symm

theorem evP_addA (e : Env R) (x : Mo × Int) (xs : Pol) (rec : Pol → Pol)
    (hrec : ∀ q, evP S e (rec q) = S.add (evP S e xs) (evP S e q)) :
    ∀ q, evP S e (addA x xs rec q)
      = S.add (S.add (S.mul (S.ofInt x.2) (evMo S e x.1)) (evP S e xs)) (evP S e q)
  | [] => (S.add_zero _).symm
  | y :: ys => by
    show evP S e (addC x rec y ys (cmpMo x.1 y.1) (addA x xs rec ys)) = _
    have ih := evP_addA e x xs rec hrec ys
    generalize hc : cmpMo x.1 y.1 = c
    cases c with
    | gt =>
      show S.add _ (evP S e (rec (y :: ys))) = _
      rw [hrec]; exact r_addA1 S _ _ _
    | lt =>
      show S.add _ (evP S e (addA x xs rec ys)) = _
      rw [ih, evP_cons]
      exact ringR S (envR S.zero [S.mul (S.ofInt x.2) (evMo S e x.1), evP S e xs,
          S.mul (S.ofInt y.2) (evMo S e y.1), evP S e ys])
        (eop.add (.v 2) (eop.add (eop.add (.v 0) (.v 1)) (.v 3)))
        (eop.add (eop.add (.v 0) (.v 1)) (eop.add (.v 2) (.v 3))) (by decide +kernel)
    | eq =>
      have hm := cmpMo_eq hc
      show evP S e (addZ x.1 (Int.add x.2 y.2) (rec ys) (isZ (Int.add x.2 y.2))) = _
      have key : S.add (S.mul (S.ofInt x.2) (evMo S e x.1)) (S.mul (S.ofInt y.2) (evMo S e y.1))
          = S.mul (S.ofInt (Int.add x.2 y.2)) (evMo S e x.1) := by
        rw [← hm, ← S.add_mul]; exact congrArg (fun t => S.mul t (evMo S e x.1)) (S.ofInt_add x.2 y.2).symm
      generalize hz : isZ (Int.add x.2 y.2) = bz
      cases bz with
      | true =>
        show evP S e (rec ys) = _
        rw [hrec, evP_cons]
        have e0 := isZ_eq hz
        rw [e0, S.ofInt_zero, S.zero_mul] at key
        rw [show S.add (S.add (S.mul (S.ofInt x.2) (evMo S e x.1)) (evP S e xs))
              (S.add (S.mul (S.ofInt y.2) (evMo S e y.1)) (evP S e ys))
            = S.add (S.add (S.mul (S.ofInt x.2) (evMo S e x.1)) (S.mul (S.ofInt y.2) (evMo S e y.1)))
              (S.add (evP S e xs) (evP S e ys)) from
          ringR S (envR S.zero [S.mul (S.ofInt x.2) (evMo S e x.1), evP S e xs,
              S.mul (S.ofInt y.2) (evMo S e y.1), evP S e ys])
            (eop.add (eop.add (.v 0) (.v 1)) (eop.add (.v 2) (.v 3)))
            (eop.add (eop.add (.v 0) (.v 2)) (eop.add (.v 1) (.v 3))) (by decide +kernel), key, S.zero_add]
      | false =>
        show S.add (S.mul (S.ofInt (Int.add x.2 y.2)) (evMo S e x.1)) (evP S e (rec ys)) = _
        rw [hrec, evP_cons, ← key]
        exact ringR S (envR S.zero [S.mul (S.ofInt x.2) (evMo S e x.1), evP S e xs,
            S.mul (S.ofInt y.2) (evMo S e y.1), evP S e ys])
          (eop.add (eop.add (.v 0) (.v 2)) (eop.add (.v 1) (.v 3)))
          (eop.add (eop.add (.v 0) (.v 1)) (eop.add (.v 2) (.v 3))) (by decide +kernel)

theorem evP_add (e : Env R) : ∀ p q, evP S e (addP p q) = S.add (evP S e p) (evP S e q)
  | [], q => (S.zero_add _).symm
  | x :: xs, q => by
    show evP S e (addA x xs (addP xs) q) = _
    rw [evP_addA S e x xs (addP xs) (evP_add e xs) q, evP_cons]

theorem evP_mulT (e : Env R) (m : Mo) (c : Int) :
    ∀ p, evP S e (mulT m c p) = S.mul (S.mul (S.ofInt c) (evMo S e m)) (evP S e p)
  | [] => (S.mul_zero _).symm
  | x :: p => by
    show S.add (S.mul (S.ofInt (Int.mul c x.2)) (evMo S e (moMul m x.1))) (evP S e (mulT m c p)) = _
    rw [evP_mulT e m c p, evMo_mul, show S.ofInt (Int.mul c x.2) = S.mul (S.ofInt c) (S.ofInt x.2) from S.ofInt_mul c x.2, evP_cons]
    exact ringR S (envR S.zero [S.ofInt c, S.ofInt x.2, evMo S e m, evMo S e x.1, evP S e p])
      (eop.add (eop.mul (eop.mul (.v 0) (.v 1)) (eop.mul (.v 2) (.v 3))) (eop.mul (eop.mul (.v 0) (.v 2)) (.v 4)))
      (eop.mul (eop.mul (.v 0) (.v 2)) (eop.add (eop.mul (.v 1) (.v 3)) (.v 4))) (by decide +kernel)

theorem evP_mul (e : Env R) : ∀ p q, evP S e (mulP p q) = S.mul (evP S e p) (evP S e q)
  | [], q => (S.zero_mul _).symm
  | x :: p, q => by
    show evP S e (addP (mulT x.1 x.2 q) (mulP p q)) = _
    rw [evP_add, evP_mulT, evP_mul e p q, evP_cons, S.add_mul]

theorem evP_neg (e : Env R) : ∀ p, evP S e (negP p) = S.neg (evP S e p)
  | [] => S.neg_zero.symm
  | x :: p => by
    show S.add (S.mul (S.ofInt (Int.neg x.2)) (evMo S e x.1)) (evP S e (negP p)) = _
    rw [evP_neg e p, evP_cons, S.neg_add, show S.ofInt (Int.neg x.2) = S.neg (S.ofInt x.2) from S.ofInt_neg x.2, S.neg_mul]

theorem evP_sub (e : Env R) (p q : Pol) : evP S e (subP p q) = S.op.sub (evP S e p) (evP S e q) := by
  show evP S e (addP p (negP q)) = _
  rw [evP_add, evP_neg]; rfl

theorem evP_cst (e : Env R) (n : Int) : evP S e (cst n) = S.ofInt n := by
  show evP S e (cstZ n (isZ n)) = _
  generalize hz : isZ n = b
  cases b with
  | true => rw [isZ_eq hz, S.ofInt_zero]; rfl
  | false =>
    show S.add (S.mul (S.ofInt n) (S.mul (S.mul S.one S.one) S.one)) S.zero = _
    rw [S.add_zero, S.mul_one, S.mul_one, S.mul_one]

theorem evMo_one (e : Env R) : evMo S e ⟨0, 0, 0⟩ = S.one := by
  show S.mul (S.mul S.one S.one) S.one = S.one
  rw [S.mul_one, S.mul_one]

def Env.get {R : Type} (e : Env R) : Nat → R
  | 0 => e.x
  | 1 => e.y
  | _ => e.z

theorem evP_var (e : Env R) : ∀ r, evP S e (var r) = e.get r
  | 0 => by
    show S.add (S.mul (S.ofInt 1) (S.mul (S.mul (S.mul S.one e.x) S.one) S.one)) S.zero = e.x
    rw [S.add_zero, S.ofInt_one, S.one_mul, S.mul_one, S.mul_one, S.one_mul]
  | 1 => by
    show S.add (S.mul (S.ofInt 1) (S.mul (S.mul S.one (S.mul S.one e.y)) S.one)) S.zero = e.y
    rw [S.add_zero, S.ofInt_one, S.one_mul, S.mul_one, S.one_mul, S.one_mul]
  | _+2 => by
    show S.add (S.mul (S.ofInt 1) (S.mul (S.mul S.one S.one) (S.mul S.one e.z))) S.zero = e.z
    rw [S.add_zero, S.ofInt_one, S.one_mul, S.mul_one, S.one_mul, S.one_mul]

theorem isNilB_eq : ∀ {p : Pol}, isNilB p = true → p = []
  | [], _ => rfl
  | _ :: _, h => absurd h false_ne_true'

theorem evP_eqB (e : Env R) {p q : Pol} (h : eqB p q = true) : evP S e p = evP S e q := by
  apply S.eq_of_sub
  have h1 := evP_sub S e p q
  rw [isNilB_eq h, evP_nil] at h1
  exact h1.symm

end

theorem powI_eq (x : Int) : ∀ n, powI x n = pw intCR x n
  | 0 => rfl
  | n+1 => by
    show Int.mul (powI x n) x = intCR.mul (pw intCR x n) x
    rw [powI_eq x n]; rfl

end LiftP
