import SignP.Points
set_option genInjectivity false
set_option genCtorIdx false
namespace SignP
open LiftP DesignKit

inductive Tag where
  | D
  | T (m : Nat)
  | R (g : Nat)

def nxt : Tag → Tag
  | .D => .T 0
  | .T m => .R m
  | .R g => .T (g+1)
def tagOf : Nat → Tag
  | 0 => .D
  | n+1 => nxt (tagOf n)
theorem tagR : ∀ g, tagOf (2*g+2) = .R g ∧ tagOf (2*g+1) = .T g
  | 0 => ⟨rfl, rfl⟩
  | g+1 => by
    have h1 : tagOf (2*g+3) = .T (g+1) := by show nxt (tagOf (2*g+2)) = _; rw [(tagR g).1]; rfl
    exact ⟨by show nxt (tagOf (2*g+3)) = _; rw [h1]; rfl, h1⟩

def b2 : Bool → Int
  | true => 1
  | false => 0

structure TF (R : Type) where
  c : R
  d : Int
  t : Nat → Int
  r : Nat → Int

section
variable {R : Type} (S : CR R)

def TF.co (f : TF R) : Tag → Int
  | .D => f.d
  | .T m => f.t m
  | .R g => f.r g
def TF.fm (f : TF R) : Fm R := ⟨f.c, fun x => f.co (tagOf x)⟩

def t4B : Nat → Bool → Bool → Bool → Bool → Int
  | 0, _, _, _, _ => 0
  | 1, i, _, k, _ => b2 i - b2 k
  | 2, i, j, k, o => b2 i + b2 j - b2 k - b2 o
  | _+3, _, j, _, o => b2 j - b2 o
def t4C : Nat → Bool → Bool → Bool → Bool → Int
  | 0, i, _, _, _ => b2 i
  | 1, i, j, k, _ => b2 i + b2 j - b2 k
  | 2, i, j, _, o => b2 i + b2 j - b2 o
  | _+3, _, j, _, _ => b2 j

def t2B : Nat → Bool → Bool → Int
  | 0, _, _ => 0
  | _+1, i, k => b2 i - b2 k
def d4C : Nat → Int
  | 0 => 1
  | 1 => 1
  | _+2 => 0
def d2C : Nat → Int
  | 0 => 1
  | _+1 => 0

def tB (c : Cyc) (r y : Nat) : Int := match c with
  | .four i j k => t4B r (Nat.beq i y) (Nat.beq j y) (Nat.beq k y) (Nat.beq 0 y)
  | .two i k => t2B r (Nat.beq i y) (Nat.beq k y)
  | .mis i k => t2B r (Nat.beq i y) (Nat.beq k y)
def tC (c : Cyc) (r y : Nat) : Int := match c with
  | .four i j k => t4C r (Nat.beq i y) (Nat.beq j y) (Nat.beq k y) (Nat.beq 0 y)
  | .two i _ => b2 (Nat.beq i y)
  | .mis i _ => b2 (Nat.beq i y)
def dC (c : Cyc) (r : Nat) : Int := match c with
  | .four _ _ _ => d4C r
  | .two _ _ => d2C r
  | .mis _ _ => d2C r

def c4B (v : Nat → R) (i k : Nat) : Nat → R
  | 0 => S.zero
  | 1 => S.op.sub (v i) (v k)
  | _+2 => S.zero
def c4C (v : Nat → R) (i : Nat) : Nat → R
  | 0 => v i
  | _+1 => S.zero
def cMB (v : Nat → R) (i k : Nat) : Nat → R
  | 0 => S.zero
  | _+1 => S.op.sub (v i) (v k)
def cMC (v : Nat → R) (i k : Nat) : Nat → R
  | 0 => v i
  | _+1 => S.op.sub (v i) (v k)
def cB (v : Nat → R) (c : Cyc) (r : Nat) : R := match c with
  | .four i _ k => c4B S v i k r
  | .two _ _ => S.zero
  | .mis i k => cMB S v i k r
def cC (v : Nat → R) (c : Cyc) (r : Nat) : R := match c with
  | .four i _ _ => c4C S v i r
  | .two i _ => c4C S v i r
  | .mis i k => cMC S v i k r

def tfL (P : Prog) (v : Nat → R) : Lab → TF R
  | .O => ⟨S.zero, 0, fun _ => 0, fun _ => 0⟩
  | .A m s => ⟨bif s then v m else S.zero, b2 s, fun y => b2 (Nat.beq m y), fun _ => 0⟩
  | .B g r => ⟨cB S v (P.cy g) r, 0, tB (P.cy g) r, fun y => b2 (Nat.beq g y)⟩
  | .C g r => ⟨cC S v (P.cy g) r, dC (P.cy g) r, tC (P.cy g) r, fun y => b2 (Nat.beq g y)⟩
def kF (P : Prog) (v : Nat → R) (x : Lab) : Fm R := (tfL S P v x).fm

def nT (P : Prog) : Nat := 2 * (P.K + P.G) + 3

def Cyc.idx (K : Nat) : Cyc → Prop
  | .four i j k => (i < K ∧ j < K ∧ k < K) ∧ (i ≠ k ∧ j ≠ k) ∧ (i ≠ 0 ∧ j ≠ 0 ∧ k ≠ 0)
  | .two i k => (i < K ∧ k < K) ∧ i ≠ k
  | .mis i k => (i < K ∧ k < K) ∧ i ≠ k

def Cyc.val (v : Nat → R) : Cyc → Prop
  | .four i j k => S.add (v i) (v j) = v k
  | .two i k => v i = v k
  | .mis _ _ => True

def Cyc.gen (v : Nat → R) : Cyc → Prop
  | .four i j _ => i = j → S.ofInt 2 ≠ S.zero ∧ v j ≠ S.zero
  | .two _ _ => True
  | .mis i k => v i ≠ v k

def Prog.Idx (P : Prog) : Prop := 0 < P.K ∧ ∀ g, g < P.G → (P.cy g).idx P.K
def Prog.Val (P : Prog) (v : Nat → R) : Prop := v 0 = S.zero ∧ ∀ g, g < P.G → (P.cy g).val S v
def Prog.Gen (P : Prog) (v : Nat → R) : Prop := ∀ g, g < P.G → (P.cy g).gen S v

def tri (P : Prog) (v : Nat → R) (a b c : Lab) : Fm R := fsub S (fsub S (kF S P v c) (kF S P v b)) (kF S P v a)

theorem tri_co (P : Prog) (v : Nat → R) (a b c : Lab) (x : Nat) :
    (tri S P v a b c).t x = (tfL S P v c).co (tagOf x) - (tfL S P v b).co (tagOf x) - (tfL S P v a).co (tagOf x) := rfl

theorem ev_tri (P : Prog) (v τ : Nat → R) (a b c : Lab) (n : Nat) :
    ev S τ n (tri S P v a b c) = S.zero ↔
      S.add (ev S τ n (kF S P v a)) (ev S τ n (kF S P v b)) = ev S τ n (kF S P v c) := by
  unfold tri
  rw [ev_sub, ev_sub]
  have e := ringR S (envR S.zero [ev S τ n (kF S P v a), ev S τ n (kF S P v b), ev S τ n (kF S P v c)])
    (eop.sub (eop.sub (.v 2) (.v 1)) (.v 0)) (eop.sub (.v 2) (.add (.v 0) (.v 1))) (by decide +kernel)
  constructor
  · intro h; exact (S.eq_of_sub (e.symm.trans h)).symm
  · intro h
    refine e.trans ?_
    show S.op.sub (ev S τ n (kF S P v c)) (S.add (ev S τ n (kF S P v a)) (ev S τ n (kF S P v b))) = S.zero
    rw [h]; exact S.add_neg _

theorem lt4 {r : Nat} (h : r < 4) : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := match r, h with
  | 0, _ => Or.inl rfl
  | 1, _ => Or.inr (Or.inl rfl)
  | 2, _ => Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => Or.inr (Or.inr (Or.inr rfl))
  | r+4, h => absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)))) (Nat.not_lt_zero r)
theorem lt2 {r : Nat} (h : r < 2) : r = 0 ∨ r = 1 := match r, h with
  | 0, _ => Or.inl rfl
  | 1, _ => Or.inr rfl
  | r+2, h => absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)) (Nat.not_lt_zero r)

theorem c0 : S.op.sub (S.op.sub S.zero S.zero) S.zero = S.zero := by
  rw [← S.ofInt_zero]; exact ringR S (envR S.zero []) (eop.sub (eop.sub (.c 0) (.c 0)) (.c 0)) (.c 0) (by decide +kernel)
theorem c1 (a : R) : S.op.sub (S.op.sub a S.zero) a = S.zero := by
  rw [← S.ofInt_zero]; exact ringR S (envR S.zero [a]) (eop.sub (eop.sub (.v 0) (.c 0)) (.v 0)) (.c 0) (by decide +kernel)
theorem c3 (a b : R) : S.op.sub (S.op.sub a (S.op.sub a b)) b = S.zero := by
  rw [← S.ofInt_zero]
  exact ringR S (envR S.zero [a, b]) (eop.sub (eop.sub (.v 0) (eop.sub (.v 0) (.v 1))) (.v 1)) (.c 0) (by decide +kernel)
theorem c4 (a b : R) : S.op.sub (S.op.sub S.zero (S.op.sub a (S.add a b))) b = S.zero := by
  rw [← S.ofInt_zero]
  exact ringR S (envR S.zero [a, b]) (eop.sub (eop.sub (.c 0) (eop.sub (.v 0) (.add (.v 0) (.v 1)))) (.v 1)) (.c 0) (by decide +kernel)
theorem c5 (a : R) : S.op.sub (S.op.sub a a) S.zero = S.zero := by
  rw [← S.ofInt_zero]; exact ringR S (envR S.zero [a]) (eop.sub (eop.sub (.v 0) (.v 0)) (.c 0)) (.c 0) (by decide +kernel)

theorem Cyc.col (v : Nat → R) (v0 : v 0 = S.zero) (c : Cyc) (hv : c.val S v) (r r' m : Nat) (s : Bool)
    (hr : r < c.sz) (hr' : r' < c.sz) (h : incC c r r' m s = true) :
    (∀ y, tC c r' y - tB c r y - b2 (Nat.beq m y) = 0) ∧ dC c r' - 0 - b2 s = 0 ∧
      S.op.sub (S.op.sub (cC S v c r') (cB S v c r)) (bif s then v m else S.zero) = S.zero := by
  have pp : ∀ {a : Nat}, (Nat.beq m a && s) = true → m = a ∧ s = true := fun h =>
    ⟨Nat.eq_of_beq_eq_true (andT h).1, (andT h).2⟩
  have pn : ∀ {a : Nat}, (Nat.beq m a && !s) = true → m = a ∧ s = false := fun h =>
    ⟨Nat.eq_of_beq_eq_true (andT h).1, by
      have h2 := (andT h).2
      cases s with
      | false => rfl
      | true => exact Bool.noConfusion h2⟩
  cases c with
  | four i j k =>
    have hk : v k = S.add (v i) (v j) := Eq.symm hv
    rcases lt4 hr with e | e | e | e <;> rcases lt4 hr' with e' | e' | e' | e' <;> subst e <;> subst e'
    · obtain ⟨e, e'⟩ := pp h
      subst e'; rw [e]
      exact ⟨fun y => (by decide : ∀ x1 x2 x3 x4 : Bool, t4C 0 x1 x2 x3 x4 - t4B 0 x1 x2 x3 x4 - b2 x1 = 0)
        (Nat.beq i y) (Nat.beq j y) (Nat.beq k y) (Nat.beq 0 y), rfl, c1 S (v i)⟩
    · exact Bool.noConfusion h
    · exact Bool.noConfusion h
    · obtain ⟨e, e'⟩ := pn h
      subst e'; rw [e]
      exact ⟨fun y => (by decide : ∀ x1 x2 x3 x4 : Bool, t4C 3 x1 x2 x3 x4 - t4B 0 x1 x2 x3 x4 - b2 x2 = 0)
        (Nat.beq i y) (Nat.beq j y) (Nat.beq k y) (Nat.beq 0 y), rfl, c0 S⟩
    · obtain ⟨e, e'⟩ := pp h
      subst e'; rw [e]
      exact ⟨fun y => (by decide : ∀ x1 x2 x3 x4 : Bool, t4C 0 x1 x2 x3 x4 - t4B 1 x1 x2 x3 x4 - b2 x3 = 0)
        (Nat.beq i y) (Nat.beq j y) (Nat.beq k y) (Nat.beq 0 y), rfl, c3 S (v i) (v k)⟩
    · obtain ⟨e, e'⟩ := pp h
      subst e'; rw [e]
      exact ⟨fun y => (by decide : ∀ x1 x2 x3 x4 : Bool, t4C 1 x1 x2 x3 x4 - t4B 1 x1 x2 x3 x4 - b2 x2 = 0)
        (Nat.beq i y) (Nat.beq j y) (Nat.beq k y) (Nat.beq 0 y), rfl, by
        show S.op.sub (S.op.sub S.zero (S.op.sub (v i) (v k))) (v j) = S.zero; rw [hk]; exact c4 S (v i) (v j)⟩
    · exact Bool.noConfusion h
    · exact Bool.noConfusion h
    · exact Bool.noConfusion h
    · obtain ⟨e, e'⟩ := pp h
      subst e'; rw [e]
      exact ⟨fun y => (by decide : ∀ x1 x2 x3 x4 : Bool, t4C 1 x1 x2 x3 x4 - t4B 2 x1 x2 x3 x4 - b2 x4 = 0)
        (Nat.beq i y) (Nat.beq j y) (Nat.beq k y) (Nat.beq 0 y), rfl, by
        show S.op.sub (S.op.sub S.zero S.zero) (v 0) = S.zero; rw [v0]; exact c0 S⟩
    · obtain ⟨e, e'⟩ := pn h
      subst e'; rw [e]
      exact ⟨fun y => (by decide : ∀ x1 x2 x3 x4 : Bool, t4C 2 x1 x2 x3 x4 - t4B 2 x1 x2 x3 x4 - b2 x3 = 0)
        (Nat.beq i y) (Nat.beq j y) (Nat.beq k y) (Nat.beq 0 y), rfl, c0 S⟩
    · exact Bool.noConfusion h
    · exact Bool.noConfusion h
    · exact Bool.noConfusion h
    · obtain ⟨e, e'⟩ := pn h
      subst e'; rw [e]
      exact ⟨fun y => (by decide : ∀ x1 x2 x3 x4 : Bool, t4C 2 x1 x2 x3 x4 - t4B 3 x1 x2 x3 x4 - b2 x1 = 0)
        (Nat.beq i y) (Nat.beq j y) (Nat.beq k y) (Nat.beq 0 y), rfl, c0 S⟩
    · obtain ⟨e, e'⟩ := pn h
      subst e'; rw [e]
      exact ⟨fun y => (by decide : ∀ x1 x2 x3 x4 : Bool, t4C 3 x1 x2 x3 x4 - t4B 3 x1 x2 x3 x4 - b2 x4 = 0)
        (Nat.beq i y) (Nat.beq j y) (Nat.beq k y) (Nat.beq 0 y), rfl, c0 S⟩
  | two i k =>
    have hk : v i = v k := hv
    rcases lt2 hr with e | e <;> rcases lt2 hr' with e' | e' <;> subst e <;> subst e'
    · obtain ⟨e, e'⟩ := pp h
      subst e'; rw [e]
      exact ⟨fun y => (by decide : ∀ x1 x2 : Bool, b2 x1 - t2B 0 x1 x2 - b2 x1 = 0)
        (Nat.beq i y) (Nat.beq k y), rfl, c1 S (v i)⟩
    · obtain ⟨e, e'⟩ := pn h
      subst e'; rw [e]
      exact ⟨fun y => (by decide : ∀ x1 x2 : Bool, b2 x1 - t2B 0 x1 x2 - b2 x1 = 0)
        (Nat.beq i y) (Nat.beq k y), rfl, c0 S⟩
    · obtain ⟨e, e'⟩ := pp h
      subst e'; rw [e]
      exact ⟨fun y => (by decide : ∀ x1 x2 : Bool, b2 x1 - t2B 1 x1 x2 - b2 x2 = 0)
        (Nat.beq i y) (Nat.beq k y), rfl, by
        show S.op.sub (S.op.sub (v i) S.zero) (v k) = S.zero; rw [← hk]; exact c1 S (v i)⟩
    · obtain ⟨e, e'⟩ := pn h
      subst e'; rw [e]
      exact ⟨fun y => (by decide : ∀ x1 x2 : Bool, b2 x1 - t2B 1 x1 x2 - b2 x2 = 0)
        (Nat.beq i y) (Nat.beq k y), rfl, c0 S⟩
  | mis i k =>
    rcases lt2 hr with e | e <;> rcases lt2 hr' with e' | e' <;> subst e <;> subst e'
    · obtain ⟨e, e'⟩ := pp h
      subst e'; rw [e]
      exact ⟨fun y => (by decide : ∀ x1 x2 : Bool, b2 x1 - t2B 0 x1 x2 - b2 x1 = 0)
        (Nat.beq i y) (Nat.beq k y), rfl, c1 S (v i)⟩
    · exact Bool.noConfusion h
    · obtain ⟨e, e'⟩ := pp h
      subst e'; rw [e]
      exact ⟨fun y => (by decide : ∀ x1 x2 : Bool, b2 x1 - t2B 1 x1 x2 - b2 x2 = 0)
        (Nat.beq i y) (Nat.beq k y), rfl, c3 S (v i) (v k)⟩
    · obtain ⟨e, e'⟩ := pn h
      subst e'; rw [e]
      exact ⟨fun y => (by decide : ∀ x1 x2 : Bool, b2 x1 - t2B 1 x1 x2 - b2 x2 = 0)
        (Nat.beq i y) (Nat.beq k y), rfl, c5 S _⟩

theorem col_ev (P : Prog) (v τ : Nat → R) (hv : P.Val S v) (n : Nat) (m : Nat) (s : Bool) (g r g' r' : Nat)
    (hb : (Lab.B g r).ok P) (hc : (Lab.C g' r').ok P) (h : inc P (.A m s) (.B g r) (.C g' r') = true) :
    S.add (ev S τ n (kF S P v (.A m s))) (ev S τ n (kF S P v (.B g r))) = ev S τ n (kF S P v (.C g' r')) := by
  have h1 := andT h
  have eg : g = g' := Nat.eq_of_beq_eq_true h1.1
  subst eg
  obtain ⟨ht, hd, hz⟩ := Cyc.col S v hv.1 (P.cy g) (hv.2 g hb.1) r r' m s hb.2 hc.2 h1.2
  refine (ev_tri S P v τ _ _ _ n).1 ((ev_const S τ (fun x => ?_) n).trans hz)
  rw [tri_co]
  cases tagOf x with
  | D => exact hd
  | T y => exact ht y
  | R y =>
    show b2 (Nat.beq g y) - b2 (Nat.beq g y) - 0 = 0
    generalize Nat.beq g y = b; revert b; decide
end
end SignP
