import DesignKit.Paley
set_option genInjectivity false
set_option genCtorIdx false
namespace LiftP
open DesignKit

structure CR (R : Type) where
  add : R → R → R
  mul : R → R → R
  neg : R → R
  zero : R
  one : R
  ofInt : Int → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_one : ∀ a, mul a one = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  ofInt_add : ∀ a b, ofInt (a + b) = add (ofInt a) (ofInt b)
  ofInt_mul : ∀ a b, ofInt (a * b) = mul (ofInt a) (ofInt b)
  ofInt_one : ofInt 1 = one

section
variable {R : Type} (S : CR R)

def CR.sub (a b : R) : R := S.add a (S.neg b)

theorem CR.zero_add (a : R) : S.add S.zero a = a := by rw [S.add_comm, S.add_zero]

theorem CR.add_left_comm (a b c : R) : S.add a (S.add b c) = S.add b (S.add a c) := by
  rw [← S.add_assoc, S.add_comm a b, S.add_assoc]

theorem CR.add_cancel {a b c : R} (h : S.add a b = S.add a c) : b = c := by
  have e : S.add (S.neg a) (S.add a b) = S.add (S.neg a) (S.add a c) := by rw [h]
  rw [← S.add_assoc, ← S.add_assoc, S.add_comm (S.neg a) a, S.add_neg, S.zero_add, S.zero_add] at e
  exact e

theorem CR.add_mul (a b c : R) : S.mul (S.add a b) c = S.add (S.mul a c) (S.mul b c) := by
  rw [S.mul_comm, S.mul_add, S.mul_comm c a, S.mul_comm c b]

theorem CR.mul_zero (a : R) : S.mul a S.zero = S.zero := by
  have e : S.add (S.mul a S.zero) (S.mul a S.zero) = S.add (S.mul a S.zero) S.zero := by
    rw [← S.mul_add, S.add_zero, S.add_zero]
  exact S.add_cancel e

theorem CR.zero_mul (a : R) : S.mul S.zero a = S.zero := by rw [S.mul_comm, S.mul_zero]

theorem CR.one_mul (a : R) : S.mul S.one a = a := by rw [S.mul_comm, S.mul_one]

theorem CR.mul_left_comm (a b c : R) : S.mul a (S.mul b c) = S.mul b (S.mul a c) := by
  rw [← S.mul_assoc, S.mul_comm a b, S.mul_assoc]

theorem CR.ofInt_zero : S.ofInt 0 = S.zero := by
  have e : S.add (S.ofInt 0) (S.ofInt 0) = S.add (S.ofInt 0) S.zero := by
    rw [← S.ofInt_add, S.add_zero]; rfl
  exact S.add_cancel e

theorem CR.neg_unique {a b : R} (h : S.add a b = S.zero) : b = S.neg a := by
  have e : S.add a b = S.add a (S.neg a) := by rw [h, S.add_neg]
  exact S.add_cancel e

theorem CR.ofInt_neg (a : Int) : S.ofInt (-a) = S.neg (S.ofInt a) := by
  apply S.neg_unique
  rw [← S.ofInt_add, zadd_neg, S.ofInt_zero]

theorem CR.neg_mul (a b : R) : S.mul (S.neg a) b = S.neg (S.mul a b) := by
  apply S.neg_unique
  rw [← S.add_mul, S.add_neg, S.zero_mul]

theorem CR.mul_neg (a b : R) : S.mul a (S.neg b) = S.neg (S.mul a b) := by
  rw [S.mul_comm, S.neg_mul, S.mul_comm]

theorem CR.neg_neg (a : R) : S.neg (S.neg a) = a := by
  have : S.add (S.neg a) a = S.zero := by rw [S.add_comm, S.add_neg]
  exact (S.neg_unique this).symm

theorem CR.neg_add (a b : R) : S.neg (S.add a b) = S.add (S.neg a) (S.neg b) := by
  apply Eq.symm; apply S.neg_unique
  rw [S.add_assoc, S.add_left_comm b, S.add_neg, S.add_zero, S.add_neg]

theorem CR.neg_zero : S.neg S.zero = S.zero := (S.neg_unique (S.add_zero S.zero)).symm

theorem CR.sub_self (a : R) : S.sub a a = S.zero := S.add_neg a

theorem CR.eq_of_sub {a b : R} (h : S.sub a b = S.zero) : a = b := by
  have e := congrArg S.neg (S.neg_unique h)
  rw [S.neg_neg, S.neg_neg] at e
  exact e.symm

noncomputable def E.evR (ρ : Nat → R) : E → R
  | .v i => ρ i
  | .c n => S.ofInt n
  | .add a b => S.add (E.evR ρ a) (E.evR ρ b)
  | .mul a b => S.mul (E.evR ρ a) (E.evR ρ b)
  | .neg a => S.neg (E.evR ρ a)
  | .sub a b => S.add (E.evR ρ a) (S.neg (E.evR ρ b))

noncomputable def evMR (ρ : Nat → R) : List Nat → R
  | [] => S.one
  | i :: m => S.mul (ρ i) (evMR ρ m)

noncomputable def evPR (ρ : Nat → R) : Poly → R
  | [] => S.zero
  | (m, c) :: p => S.add (S.mul (S.ofInt c) (evMR S ρ m)) (evPR ρ p)

theorem evMR_insM (ρ : Nat → R) (i : Nat) (m : List Nat) :
    evMR S ρ (insM i m) = S.mul (ρ i) (evMR S ρ m) := by
  induction m with
  | nil => rfl
  | cons j m ih =>
    unfold insM
    cases Nat.ble i j with
    | true => rfl
    | false =>
      show S.mul (ρ j) (evMR S ρ (insM i m)) = S.mul (ρ i) (S.mul (ρ j) (evMR S ρ m))
      rw [ih, S.mul_left_comm]

theorem evMR_mulM (ρ : Nat → R) (l m : List Nat) :
    evMR S ρ (mulM l m) = S.mul (evMR S ρ l) (evMR S ρ m) := by
  induction l with
  | nil => exact (S.one_mul _).symm
  | cons i l ih =>
    show evMR S ρ (insM i (mulM l m)) = S.mul (S.mul (ρ i) (evMR S ρ l)) (evMR S ρ m)
    rw [evMR_insM, ih, S.mul_assoc]

theorem evPR_insP (ρ : Nat → R) (m : List Nat) (c : Int) (p : Poly) :
    evPR S ρ (insP m c p) = S.add (S.mul (S.ofInt c) (evMR S ρ m)) (evPR S ρ p) := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    obtain ⟨m', c'⟩ := x
    unfold insP
    cases h : eqM m m' with
    | true =>
      show S.add (S.mul (S.ofInt (c + c')) (evMR S ρ m')) (evPR S ρ p)
        = S.add (S.mul (S.ofInt c) (evMR S ρ m)) (S.add (S.mul (S.ofInt c') (evMR S ρ m')) (evPR S ρ p))
      rw [eqM_eq h, S.ofInt_add, S.add_mul, S.add_assoc]
    | false =>
      show evPR S ρ (match ltM m m' with
        | true => (m, c) :: (m', c') :: p
        | false => (m', c') :: insP m c p) = _
      cases ltM m m' with
      | true => rfl
      | false =>
        show S.add (S.mul (S.ofInt c') (evMR S ρ m')) (evPR S ρ (insP m c p))
          = S.add (S.mul (S.ofInt c) (evMR S ρ m)) (S.add (S.mul (S.ofInt c') (evMR S ρ m')) (evPR S ρ p))
        rw [ih, S.add_left_comm]

theorem evPR_addP (ρ : Nat → R) (p q : Poly) :
    evPR S ρ (addP p q) = S.add (evPR S ρ p) (evPR S ρ q) := by
  induction p with
  | nil => exact (S.zero_add _).symm
  | cons x p ih =>
    obtain ⟨m, c⟩ := x
    show evPR S ρ (insP m c (addP p q)) = S.add (S.add (S.mul (S.ofInt c) (evMR S ρ m)) (evPR S ρ p)) (evPR S ρ q)
    rw [evPR_insP, ih, S.add_assoc]

theorem evPR_mulT (ρ : Nat → R) (m : List Nat) (c : Int) (p : Poly) :
    evPR S ρ (mulT m c p) = S.mul (S.mul (S.ofInt c) (evMR S ρ m)) (evPR S ρ p) := by
  induction p with
  | nil => exact (S.mul_zero _).symm
  | cons x p ih =>
    obtain ⟨m', c'⟩ := x
    show S.add (S.mul (S.ofInt (c * c')) (evMR S ρ (mulM m m'))) (evPR S ρ (mulT m c p))
      = S.mul (S.mul (S.ofInt c) (evMR S ρ m)) (S.add (S.mul (S.ofInt c') (evMR S ρ m')) (evPR S ρ p))
    rw [ih, evMR_mulM, S.mul_add, S.ofInt_mul]
    congr 1
    rw [S.mul_assoc, S.mul_assoc, S.mul_left_comm (S.ofInt c') (evMR S ρ m)]

theorem evPR_mulP (ρ : Nat → R) (p q : Poly) :
    evPR S ρ (mulP p q) = S.mul (evPR S ρ p) (evPR S ρ q) := by
  induction p with
  | nil => exact (S.zero_mul _).symm
  | cons x p ih =>
    obtain ⟨m, c⟩ := x
    show evPR S ρ (addP (mulT m c q) (mulP p q)) = S.mul (S.add (S.mul (S.ofInt c) (evMR S ρ m)) (evPR S ρ p)) (evPR S ρ q)
    rw [evPR_addP, evPR_mulT, ih, S.add_mul]

theorem evPR_neg (ρ : Nat → R) (p : Poly) : evPR S ρ (mulT [] (-1) p) = S.neg (evPR S ρ p) := by
  rw [evPR_mulT]
  show S.mul (S.mul (S.ofInt (-1)) S.one) (evPR S ρ p) = S.neg (evPR S ρ p)
  rw [S.mul_one, S.ofInt_neg, S.ofInt_one, S.neg_mul, S.one_mul]

theorem evPR_norm (ρ : Nat → R) (e : E) : evPR S ρ e.norm = E.evR S ρ e := by
  induction e with
  | v i =>
    show S.add (S.mul (S.ofInt 1) (S.mul (ρ i) S.one)) S.zero = ρ i
    rw [S.add_zero, S.ofInt_one, S.one_mul, S.mul_one]
  | c n =>
    show S.add (S.mul (S.ofInt n) S.one) S.zero = S.ofInt n
    rw [S.add_zero, S.mul_one]
  | add a b iha ihb =>
    show evPR S ρ (addP a.norm b.norm) = S.add (E.evR S ρ a) (E.evR S ρ b)
    rw [evPR_addP, iha, ihb]
  | mul a b iha ihb =>
    show evPR S ρ (mulP a.norm b.norm) = S.mul (E.evR S ρ a) (E.evR S ρ b)
    rw [evPR_mulP, iha, ihb]
  | neg a iha =>
    show evPR S ρ (mulT [] (-1) a.norm) = S.neg (E.evR S ρ a)
    rw [evPR_neg, iha]
  | sub a b iha ihb =>
    show evPR S ρ (addP a.norm (mulT [] (-1) b.norm)) = S.add (E.evR S ρ a) (S.neg (E.evR S ρ b))
    rw [evPR_addP, evPR_neg, iha, ihb]

theorem evPR_zeroP (ρ : Nat → R) {p : Poly} (h : zeroP p = true) : evPR S ρ p = S.zero := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    obtain ⟨m, c⟩ := x
    unfold zeroP at h
    cases hc : isZ c with
    | true =>
      rw [hc] at h
      show S.add (S.mul (S.ofInt c) (evMR S ρ m)) (evPR S ρ p) = S.zero
      rw [isZ_eq hc, S.ofInt_zero, S.zero_mul, S.zero_add]; exact ih h
    | false => rw [hc] at h; exact nomatch h

theorem ringR (ρ : Nat → R) (a b : E) (h : zeroP (E.sub a b).norm = true) :
    E.evR S ρ a = E.evR S ρ b := by
  apply S.eq_of_sub
  have := evPR_norm S ρ (E.sub a b)
  rw [evPR_zeroP S ρ h] at this
  exact this.symm

def envR (z : R) : List R → Nat → R
  | [], _ => z
  | a :: _, 0 => a
  | _ :: l, i+1 => envR z l i

end

def intCR : CR Int where
  add := Int.add
  mul := Int.mul
  neg := Int.neg
  zero := 0
  one := 1
  ofInt := fun a => a
  add_assoc := zadd_assoc
  add_comm := zadd_comm
  add_zero := zadd_zero
  add_neg := zadd_neg
  mul_assoc := zmul_assoc
  mul_comm := zmul_comm
  mul_one := zmul_one
  mul_add := zmul_add
  ofInt_add := fun _ _ => rfl
  ofInt_mul := fun _ _ => rfl
  ofInt_one := rfl

end LiftP
