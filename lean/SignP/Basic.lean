import SignP.Defs
set_option genInjectivity false
set_option genCtorIdx false
namespace SignP
open LiftP DesignKit

theorem fchoice {A : Type} (d : A) {P : Nat → A → Prop} :
    ∀ n, (∀ i, i < n → ∃ a, P i a) → ∃ f : Nat → A, ∀ i, i < n → P i (f i)
  | 0, _ => ⟨fun _ => d, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | n+1, h => by
    obtain ⟨f, hf⟩ := fchoice d n (fun i hi => h i (Nat.lt_succ_of_lt hi))
    obtain ⟨a, ha⟩ := h n (Nat.lt_succ_self n)
    refine ⟨fun i => bif Nat.beq i n then a else f i, fun i hi => ?_⟩
    show P i (bif Nat.beq i n then a else f i)
    cases hb : Nat.beq i n with
    | true =>
      have e : i = n := Nat.eq_of_beq_eq_true hb
      rw [e]; exact ha
    | false =>
      cases lt_cases_succ hi with
      | inl hl => exact hf i hl
      | inr he => rw [he, beq_refl'] at hb; exact absurd hb (fun e => Bool.noConfusion e)

theorem dec_all {P Q : Nat → Prop} (h : ∀ i, P i ∨ Q i) :
    ∀ n, (∀ i, i < n → P i) ∨ ∃ i, i < n ∧ Q i
  | 0 => Or.inl (fun i hi => absurd hi (Nat.not_lt_zero i))
  | n+1 => by
    cases dec_all h n with
    | inr hq => obtain ⟨i, hi, hQ⟩ := hq; exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, hQ⟩
    | inl hp =>
      cases h n with
      | inr hQ => exact Or.inr ⟨n, Nat.lt_succ_self n, hQ⟩
      | inl hP =>
        refine Or.inl (fun i hi => ?_)
        cases lt_cases_succ hi with
        | inl hl => exact hp i hl
        | inr he => rw [he]; exact hP

theorem btf {b : Bool} (h : b = true) (h' : b = false) : False := by rw [h] at h'; exact Bool.noConfusion h'

theorem nbeqF {i j : Nat} (h : i ≠ j) : Nat.beq i j = false := by
  cases hb : Nat.beq i j with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem fin_dec {n : Nat} (x y : Fin n) : x = y ∨ x ≠ y := by
  cases Nat.decEq x.val y.val with
  | isTrue h => exact Or.inl (Fin.eq_of_val_eq h)
  | isFalse h => exact Or.inr (fun e => h (congrArg Fin.val e))

theorem sort_fin {n : Nat} (Pr : Fin n → Fin n → Fin n → Prop)
    (h12 : ∀ x y z, Pr x y z → Pr y x z) (h23 : ∀ x y z, Pr x y z → Pr x z y)
    (hs : ∀ x y z, x.val < y.val → y.val < z.val → Pr x y z) :
    ∀ x y z, x ≠ y → x ≠ z → y ≠ z → Pr x y z := by
  have tri : ∀ a b : Fin n, a ≠ b → a.val < b.val ∨ b.val < a.val := fun a b h =>
    match Nat.lt_or_ge a.val b.val with
    | Or.inl l => Or.inl l
    | Or.inr g => Or.inr (Nat.lt_of_le_of_ne g (fun e => h (Fin.eq_of_val_eq e.symm)))
  intro i j k ij ik jk
  cases tri i j ij with
  | inl hij =>
    cases tri j k jk with
    | inl hjk => exact hs i j k hij hjk
    | inr hkj =>
      cases tri i k ik with
      | inl hik => exact h23 i k j (hs i k j hik hkj)
      | inr hki => exact h23 _ _ _ (h12 _ _ _ (hs k i j hki hij))
  | inr hji =>
    cases tri i k ik with
    | inl hik => exact h12 j i k (hs j i k hji hik)
    | inr hki =>
      cases tri j k jk with
      | inl hjk => exact h12 _ _ _ (h23 _ _ _ (hs j k i hjk hki))
      | inr hkj => exact h12 _ _ _ (h23 _ _ _ (h12 _ _ _ (hs k j i hkj hji)))

section
variable {R : Type} (S : CR R)

theorem det_same12 (u w : V3 R) : det3 S.op u u w = S.ofInt 0 :=
  ringR S (envR S.zero (flat2 [u, w] [])) (det3 eop (vE 0) (vE 0) (vE 1)) (.c 0) (by decide +kernel)

theorem det_ex_id (a b c x y z : V3 R) :
    S.op.mul (det3 S.op a b c) (det3 S.op x y z) =
      S.op.add (S.op.add (S.op.mul (det3 S.op a y z) (det3 S.op x b c))
        (S.op.mul (det3 S.op b y z) (det3 S.op a x c))) (S.op.mul (det3 S.op c y z) (det3 S.op a b x)) :=
  ringR S (envR S.zero (flat2 [a, b, c, x, y, z] []))
    (eop.mul (det3 eop (vE 0) (vE 1) (vE 2)) (det3 eop (vE 3) (vE 4) (vE 5)))
    (eop.add (eop.add (eop.mul (det3 eop (vE 0) (vE 4) (vE 5)) (det3 eop (vE 3) (vE 1) (vE 2)))
      (eop.mul (det3 eop (vE 1) (vE 4) (vE 5)) (det3 eop (vE 0) (vE 3) (vE 2))))
      (eop.mul (det3 eop (vE 2) (vE 4) (vE 5)) (det3 eop (vE 0) (vE 1) (vE 3)))) (by decide +kernel)

end

section
variable {K : Type} (F : DField K)

theorem neg_ne {a : K} (h : a ≠ F.zero) : F.neg a ≠ F.zero := fun e => h (by
  have := congrArg F.neg e
  rw [F.toCR.neg_neg, F.toCR.neg_zero] at this; exact this)

theorem det_ne12 {u v w : V3 K} (h : det3 F.toCR.op u v w ≠ F.zero) : det3 F.toCR.op v u w ≠ F.zero := by
  rw [det_swap12 F.toCR u v w]; exact neg_ne F h
theorem det_ne23 {u v w : V3 K} (h : det3 F.toCR.op u v w ≠ F.zero) : det3 F.toCR.op u w v ≠ F.zero := by
  rw [det_swap23 F.toCR u v w]; exact neg_ne F h

theorem det_exch {x y z a b c : V3 K} (h : det3 F.toCR.op x y z ≠ F.zero) (h' : det3 F.toCR.op a b c ≠ F.zero) :
    det3 F.toCR.op a y z ≠ F.zero ∨ det3 F.toCR.op b y z ≠ F.zero ∨ det3 F.toCR.op c y z ≠ F.zero := by
  cases F.dec (det3 F.toCR.op a y z) with
  | inr h1 => exact Or.inl h1
  | inl h1 =>
    cases F.dec (det3 F.toCR.op b y z) with
    | inr h2 => exact Or.inr (Or.inl h2)
    | inl h2 =>
      cases F.dec (det3 F.toCR.op c y z) with
      | inr h3 => exact Or.inr (Or.inr h3)
      | inl h3 =>
        refine absurd ?_ h
        have e := det_ex_id F.toCR a b c x y z
        rw [h1, h2, h3] at e
        have e0 : ∀ t : K, F.toCR.op.mul F.zero t = F.zero := fun t => F.toCR.zero_mul t
        have a0 : F.toCR.op.add F.zero F.zero = F.zero := F.toCR.add_zero _
        rw [e0, e0, e0, a0, a0] at e
        cases F.mul_eq_zero e with
        | inl h4 => exact absurd h4 h'
        | inr h4 => exact h4

def Mat3.ofRep {n : Nat} (B : Fin n → Fin n → Fin n → Prop)
    (h : ∃ (K : Type) (F : DField K) (v : Fin n → V3 K), ∀ x y z, B x y z ↔ det3 F.toCR.op (v x) (v y) (v z) ≠ F.zero)
    (hne : ∃ x y z, B x y z) : Mat3 n where
  B := B
  swap12 := by
    intro x y z hB; obtain ⟨K, F, v, hv⟩ := h
    exact (hv y x z).2 (det_ne12 F ((hv x y z).1 hB))
  swap23 := by
    intro x y z hB; obtain ⟨K, F, v, hv⟩ := h
    exact (hv x z y).2 (det_ne23 F ((hv x y z).1 hB))
  ne12 := by
    intro x y z hB e; obtain ⟨K, F, v, hv⟩ := h
    rw [e] at hB
    refine (hv y y z).1 hB ?_
    rw [det_same12]; exact F.toCR.ofInt_zero
  nonempty := hne
  exch := by
    intro x y z a b c h1 h2; obtain ⟨K, F, v, hv⟩ := h
    cases det_exch F ((hv x y z).1 h1) ((hv a b c).1 h2) with
    | inl h => exact Or.inl ((hv a y z).2 h)
    | inr h => cases h with
      | inl h => exact Or.inr (Or.inl ((hv b y z).2 h))
      | inr h => exact Or.inr (Or.inr ((hv c y z).2 h))

end

def exF {A : Type} (d : A) {n : Nat} (V : Fin n → A) (i : Nat) : A := match Nat.decLt i n with
  | .isTrue h => V ⟨i, h⟩
  | .isFalse _ => d
theorem exF_eq {A : Type} (d : A) {n : Nat} (V : Fin n → A) (i : Fin n) : exF d V i.val = V i := by
  unfold exF
  cases Nat.decLt i.val n with
  | isTrue h => rfl
  | isFalse h => exact absurd i.isLt h

theorem Mat3.ne13 {n : Nat} (M : Mat3 n) {x y z : Fin n} (h : M.B x y z) : x ≠ z := M.ne12 (M.swap23 h)
theorem Mat3.ne23 {n : Nat} (M : Mat3 n) {x y z : Fin n} (h : M.B x y z) : y ≠ z := M.ne13 (M.swap12 h)

theorem Mat3.exch_std {n : Nat} (M : Mat3 n) {x y z a b c : Fin n} (h : M.B x y z) (h' : M.B a b c)
    (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) :
    ∃ w, (w = a ∨ w = b ∨ w = c) ∧ (w ≠ x ∧ w ≠ y ∧ w ≠ z) ∧ M.B w y z := by
  cases M.exch h h' with
  | inl h => exact ⟨a, Or.inl rfl, ⟨ha.symm, M.ne12 h, M.ne13 h⟩, h⟩
  | inr h => cases h with
    | inl h => exact ⟨b, Or.inr (Or.inl rfl), ⟨hb.symm, M.ne12 h, M.ne13 h⟩, h⟩
    | inr h => exact ⟨c, Or.inr (Or.inr rfl), ⟨hc.symm, M.ne12 h, M.ne13 h⟩, h⟩

end SignP
