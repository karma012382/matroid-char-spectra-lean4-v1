import SignP.Basic
set_option genInjectivity false
set_option genCtorIdx false
namespace SignP
open LiftP DesignKit

def sgn : Int → Int
  | .ofNat 0 => 0
  | .ofNat (_+1) => 1
  | .negSucc _ => -1

theorem int3 (a : Int) : a = 0 ∨ (∃ k, a = Int.ofNat (k+1)) ∨ ∃ k, a = Int.negSucc k := by
  cases a with
  | ofNat n => cases n with
    | zero => exact Or.inl rfl
    | succ k => exact Or.inr (Or.inl ⟨k, rfl⟩)
  | negSucc k => exact Or.inr (Or.inr ⟨k, rfl⟩)

theorem sgn_vals (a : Int) : sgn a = -1 ∨ sgn a = 0 ∨ sgn a = 1 := by
  cases int3 a with
  | inl h => rw [h]; exact Or.inr (Or.inl rfl)
  | inr h => cases h with
    | inl h => obtain ⟨k, h⟩ := h; rw [h]; exact Or.inr (Or.inr rfl)
    | inr h => obtain ⟨k, h⟩ := h; rw [h]; exact Or.inl rfl

theorem one_ne0 : (1 : Int) ≠ 0 := by decide
theorem mone_ne0 : (-1 : Int) ≠ 0 := by decide

theorem sgn_ne {a : Int} (h : a ≠ 0) : sgn a ≠ 0 := by
  cases int3 a with
  | inl h' => exact absurd h' h
  | inr h' => cases h' with
    | inl h' => obtain ⟨k, h'⟩ := h'; rw [h']; exact one_ne0
    | inr h' => obtain ⟨k, h'⟩ := h'; rw [h']; exact mone_ne0

theorem sgn_neg (a : Int) : sgn (-a) = -(sgn a) := by
  cases int3 a with
  | inl h' => rw [h']; rfl
  | inr h' => cases h' with
    | inl h' => obtain ⟨k, h'⟩ := h'; rw [h']; rfl
    | inr h' => obtain ⟨k, h'⟩ := h'; rw [h']; rfl

theorem sgn_mul (a b : Int) : sgn (a * b) = sgn a * sgn b := by
  cases int3 a with
  | inl h => rw [h, zzero_mul]; show (0 : Int) = 0 * sgn b; rw [zzero_mul]
  | inr h =>
    cases int3 b with
    | inl h' => rw [h', zmul_zero]; show (0 : Int) = sgn a * 0; rw [zmul_zero]
    | inr h' =>
      cases h with
      | inl h => obtain ⟨k, h⟩ := h; cases h' with
        | inl h' => obtain ⟨l, h'⟩ := h'; rw [h, h']; rfl
        | inr h' => obtain ⟨l, h'⟩ := h'; rw [h, h']; rfl
      | inr h => obtain ⟨k, h⟩ := h; cases h' with
        | inl h' => obtain ⟨l, h'⟩ := h'; rw [h, h']; rfl
        | inr h' => obtain ⟨l, h'⟩ := h'; rw [h, h']; rfl

theorem GPSign.swap12 {a b c : Int} (h : GPSign a b c) : GPSign b a c := by
  cases h with
  | inl h => exact Or.inl ⟨h.2.1, h.1, h.2.2⟩
  | inr h =>
    have f : ∀ v : Int, (a = v ∨ b = v ∨ c = v) → (b = v ∨ a = v ∨ c = v) := fun v h =>
      h.elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim Or.inl (fun h => Or.inr (Or.inr h)))
    exact Or.inr ⟨f _ h.1, f _ h.2⟩
theorem GPSign.swap23 {a b c : Int} (h : GPSign a b c) : GPSign a c b := by
  cases h with
  | inl h => exact Or.inl ⟨h.1, h.2.2, h.2.1⟩
  | inr h =>
    have f : ∀ v : Int, (a = v ∨ b = v ∨ c = v) → (a = v ∨ c = v ∨ b = v) := fun v h =>
      h.elim Or.inl (fun h => h.elim (fun h => Or.inr (Or.inr h)) (fun h => Or.inr (Or.inl h)))
    exact Or.inr ⟨f _ h.1, f _ h.2⟩
theorem GPSign.neg {a b c : Int} (h : GPSign a b c) : GPSign (-a) (-b) (-c) := by
  cases h with
  | inl h => exact Or.inl ⟨by rw [h.1]; rfl, by rw [h.2.1]; rfl, by rw [h.2.2]; rfl⟩
  | inr h =>
    have f : ∀ v : Int, (a = v ∨ b = v ∨ c = v) → (-a = -v ∨ -b = -v ∨ -c = -v) := fun v h =>
      h.elim (fun h => Or.inl (congrArg Int.neg h)) (fun h => Or.inr (h.elim (fun h => Or.inl (congrArg Int.neg h))
        (fun h => Or.inr (congrArg Int.neg h))))
    exact Or.inr ⟨f (-1) h.2, f 1 h.1⟩

theorem gp_of_sum {a b c : Int} (h : a + b + c = 0) : GPSign (sgn a) (sgn b) (sgn c) := by
  have key : ∀ a b c : Int, a + b + c = 0 → ∀ k, a = Int.ofNat (k+1) → (sgn b = -1 ∨ sgn c = -1) := by
    intro a b c h k ha
    cases int3 b with
    | inr hb => cases hb with
      | inr hb => obtain ⟨l, hb⟩ := hb; rw [hb]; exact Or.inl rfl
      | inl hb =>
        obtain ⟨l, hb⟩ := hb
        cases int3 c with
        | inr hc => cases hc with
          | inr hc => obtain ⟨m, hc⟩ := hc; rw [hc]; exact Or.inr rfl
          | inl hc => obtain ⟨m, hc⟩ := hc; rw [ha, hb, hc] at h
                      exact absurd (Int.ofNat.inj h) (fun e => Nat.noConfusion e)
        | inl hc => rw [ha, hb, hc] at h; exact absurd (Int.ofNat.inj h) (fun e => Nat.noConfusion e)
    | inl hb =>
      cases int3 c with
      | inr hc => cases hc with
        | inr hc => obtain ⟨m, hc⟩ := hc; rw [hc]; exact Or.inr rfl
        | inl hc => obtain ⟨m, hc⟩ := hc; rw [ha, hb, hc] at h
                    exact absurd (Int.ofNat.inj h) (fun e => Nat.noConfusion e)
      | inl hc => rw [ha, hb, hc] at h; exact absurd (Int.ofNat.inj h) (fun e => Nat.noConfusion e)
  have rot : ∀ a b c : Int, a + b + c = 0 → b + a + c = 0 := fun a b c h => by rw [zadd_comm b a]; exact h
  have rot' : ∀ a b c : Int, a + b + c = 0 → a + c + b = 0 := fun a b c h => by
    rw [zadd_assoc, zadd_comm c b, ← zadd_assoc]; exact h
  have pos : ∀ a b c : Int, a + b + c = 0 → ∀ k, a = Int.ofNat (k+1) → GPSign (sgn a) (sgn b) (sgn c) :=
    fun a b c h k ha => Or.inr ⟨Or.inl (by rw [ha]; rfl), Or.inr (key a b c h k ha)⟩
  have any : ∀ a b c : Int, a + b + c = 0 → a ≠ 0 → GPSign (sgn a) (sgn b) (sgn c) := by
    intro a b c h ha
    cases int3 a with
    | inl h0 => exact absurd h0 ha
    | inr h1 => cases h1 with
      | inl h1 => obtain ⟨k, h1⟩ := h1; exact pos a b c h k h1
      | inr h1 =>
        obtain ⟨k, h1⟩ := h1
        have h2 : -a + -b + -c = 0 := by rw [← zneg_add, ← zneg_add, h]; decide
        have h3 := (pos (-a) (-b) (-c) h2 k (by rw [h1]; rfl)).neg
        rw [← sgn_neg, ← sgn_neg, ← sgn_neg] at h3
        have nn : ∀ t : Int, - -t = t := fun t => by cases t with
          | ofNat n => cases n <;> rfl
          | negSucc n => rfl
        rw [nn, nn, nn] at h3; exact h3
  cases Int.decEq a 0 with
  | isFalse ha => exact any a b c h ha
  | isTrue ha =>
    cases Int.decEq b 0 with
    | isFalse hb => exact (any b a c (rot _ _ _ h) hb).swap12
    | isTrue hb =>
      refine Or.inl ⟨by rw [ha]; rfl, by rw [hb]; rfl, ?_⟩
      rw [ha, hb] at h
      have : c = 0 := by
        have e : (0 : Int) + 0 + c = c := by show (0 : Int) + c = c; exact zzero_add c
        rw [← e]; exact h
      rw [this]; rfl

def os (i j : Nat) : Int := match Nat.blt i j with
  | true => 1
  | false => match Nat.blt j i with
    | true => -1
    | false => 0

theorem blt_asymm {i j : Nat} (h : Nat.blt i j = true) : Nat.blt j i = false := by
  cases hb : Nat.blt j i with
  | false => rfl
  | true => exact absurd (Nat.lt_trans (bltT h) (bltT hb)) (Nat.lt_irrefl i)

theorem os_neg (i j : Nat) : os j i = -(os i j) := by
  unfold os
  cases h : Nat.blt i j with
  | true => rw [blt_asymm h]
  | false => cases Nat.blt j i <;> rfl

theorem os_vals {i j : Nat} (h : i ≠ j) : os i j = 1 ∨ os i j = -1 := by
  unfold os
  cases h1 : Nat.blt i j with
  | true => exact Or.inl rfl
  | false => cases h2 : Nat.blt j i with
    | true => exact Or.inr rfl
    | false =>
      exfalso
      cases Nat.lt_or_ge i j with
      | inl hl => exact btf (Nat.ble_eq_true_of_le hl) h1
      | inr hg => exact btf (Nat.ble_eq_true_of_le (Nat.lt_of_le_of_ne hg (fun e => h e.symm))) h2

def ep (i j k : Nat) : Int := os i j * os i k * os j k

theorem ep12 (i j k : Nat) : ep j i k = -(ep i j k) := by
  unfold ep; rw [os_neg i j]
  exact ring3 (os i j) (os i k) (os j k) (fun a b c => .mul (.mul (.neg a) c) b) (fun a b c => .neg (.mul (.mul a b) c)) rfl
theorem ep23 (i j k : Nat) : ep i k j = -(ep i j k) := by
  unfold ep; rw [os_neg j k]
  exact ring3 (os i j) (os i k) (os j k) (fun a b c => .mul (.mul b a) (.neg c)) (fun a b c => .neg (.mul (.mul a b) c)) rfl
theorem ep_vals {i j k : Nat} (h1 : i ≠ j) (h2 : i ≠ k) (h3 : j ≠ k) : ep i j k = 1 ∨ ep i j k = -1 := by
  unfold ep
  cases os_vals h1 with
  | inl a => cases os_vals h2 with
    | inl b => cases os_vals h3 with
      | inl c => rw [a, b, c]; exact Or.inl rfl
      | inr c => rw [a, b, c]; exact Or.inr rfl
    | inr b => cases os_vals h3 with
      | inl c => rw [a, b, c]; exact Or.inr rfl
      | inr c => rw [a, b, c]; exact Or.inl rfl
  | inr a => cases os_vals h2 with
    | inl b => cases os_vals h3 with
      | inl c => rw [a, b, c]; exact Or.inr rfl
      | inr c => rw [a, b, c]; exact Or.inl rfl
    | inr b => cases os_vals h3 with
      | inl c => rw [a, b, c]; exact Or.inl rfl
      | inr c => rw [a, b, c]; exact Or.inr rfl

def zI : Int → Bool
  | .ofNat 0 => true
  | .ofNat (_+1) => false
  | .negSucc _ => false
theorem zI_eq {a : Int} (h : zI a = true) : a = 0 := by
  cases int3 a with
  | inl h' => exact h'
  | inr h' => cases h' with
    | inl h' => obtain ⟨k, h'⟩ := h'; rw [h'] at h; exact Bool.noConfusion h
    | inr h' => obtain ⟨k, h'⟩ := h'; rw [h'] at h; exact Bool.noConfusion h

def dZ (u v w : V3 Int) : Int := det3 intCR.op u v w

theorem dZ12 (u v w : V3 Int) : dZ v u w = -(dZ u v w) := det_swap12 intCR u v w
theorem dZ23 (u v w : V3 Int) : dZ u w v = -(dZ u v w) := det_swap23 intCR u v w

theorem gp_id (x a b c d : V3 Int) :
    dZ x a b * dZ x c d + -(dZ x a c * dZ x b d) + dZ x a d * dZ x b c = 0 :=
  ringR intCR (envR (0 : Int) (flat2 [x, a, b, c, d] []))
    (.add (.add (.mul (det3 eop (vE 0) (vE 1) (vE 2)) (det3 eop (vE 0) (vE 3) (vE 4)))
      (.neg (.mul (det3 eop (vE 0) (vE 1) (vE 3)) (det3 eop (vE 0) (vE 2) (vE 4)))))
      (.mul (det3 eop (vE 0) (vE 1) (vE 4)) (det3 eop (vE 0) (vE 2) (vE 3)))) (.c 0) (by decide +kernel)

section
variable {n : Nat} (V : Fin n → V3 Int) (nb : Fin n → Fin n → Fin n → Bool)

def chi (x y z : Fin n) : Int := match zI (dZ (V x) (V y) (V z)) with
  | false => sgn (dZ (V x) (V y) (V z))
  | true => match nb x y z with
    | true => 0
    | false => ep x.val y.val z.val

structure RelaxOK : Prop where
  s12 : ∀ x y z, nb y x z = nb x y z
  s23 : ∀ x y z, nb x z y = nb x y z
  same : ∀ x z, nb x x z = true

  weak : ∀ x y z, nb x y z = true → dZ (V x) (V y) (V z) = 0

  hyp : ∀ x y z w, nb x y z = false → dZ (V x) (V y) (V z) = 0 → w ≠ x → w ≠ y → w ≠ z →
    dZ (V x) (V y) (V w) ≠ 0

theorem zI_true {a : Int} (h : a = 0) : zI a = true := by rw [h]; rfl
theorem zI_false {a : Int} (h : a ≠ 0) : zI a = false := by
  cases hz : zI a with
  | false => rfl
  | true => exact absurd (zI_eq hz) h
theorem zI_neg (a : Int) : zI (-a) = zI a := by
  cases a with
  | ofNat n => cases n <;> rfl
  | negSucc n => rfl

variable {V nb}

theorem chi_det {x y z : Fin n} (h : dZ (V x) (V y) (V z) ≠ 0) : chi V nb x y z = sgn (dZ (V x) (V y) (V z)) := by
  unfold chi; rw [zI_false h]
theorem chi_nb {x y z : Fin n} (h : dZ (V x) (V y) (V z) = 0) (h' : nb x y z = true) : chi V nb x y z = 0 := by
  unfold chi; rw [zI_true h, h']
theorem chi_rel {x y z : Fin n} (h : dZ (V x) (V y) (V z) = 0) (h' : nb x y z = false) :
    chi V nb x y z = ep x.val y.val z.val := by
  unfold chi; rw [zI_true h, h']

variable (H : RelaxOK V nb)
include H

theorem RelaxOK.ne {x y z : Fin n} (h : nb x y z = false) : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · rw [e, H.same] at h; exact Bool.noConfusion h
  · rw [e, ← H.s23, H.same] at h; exact Bool.noConfusion h
  · rw [e, ← H.s12, ← H.s23, H.same] at h; exact Bool.noConfusion h

theorem chi12 (x y z : Fin n) : chi V nb y x z = -(chi V nb x y z) := by
  unfold chi
  rw [dZ12, zI_neg, H.s12]
  cases zI (dZ (V x) (V y) (V z)) with
  | false => exact sgn_neg _
  | true => cases nb x y z with
    | true => rfl
    | false => exact ep12 _ _ _
theorem chi23 (x y z : Fin n) : chi V nb x z y = -(chi V nb x y z) := by
  unfold chi
  rw [dZ23, zI_neg, H.s23]
  cases zI (dZ (V x) (V y) (V z)) with
  | false => exact sgn_neg _
  | true => cases nb x y z with
    | true => rfl
    | false => exact ep23 _ _ _

theorem chi_vals (x y z : Fin n) : chi V nb x y z = -1 ∨ chi V nb x y z = 0 ∨ chi V nb x y z = 1 := by
  cases Int.decEq (dZ (V x) (V y) (V z)) 0 with
  | isFalse h => rw [chi_det h]; exact sgn_vals _
  | isTrue h =>
    cases hn : nb x y z with
    | true => rw [chi_nb h hn]; exact Or.inr (Or.inl rfl)
    | false =>
      have hne := H.ne hn
      rw [chi_rel h hn]
      have v : ∀ {a b : Fin n}, a ≠ b → a.val ≠ b.val := fun h e => h (Fin.eq_of_val_eq e)
      cases ep_vals (v hne.1) (v hne.2.1) (v hne.2.2) with
      | inl e => exact Or.inr (Or.inr e)
      | inr e => exact Or.inl e

theorem chi_supp (x y z : Fin n) : nb x y z = false ↔ chi V nb x y z ≠ 0 := by
  constructor
  · intro hn
    cases Int.decEq (dZ (V x) (V y) (V z)) 0 with
    | isFalse h => rw [chi_det h]; exact sgn_ne h
    | isTrue h =>
      have hne := H.ne hn
      have v : ∀ {a b : Fin n}, a ≠ b → a.val ≠ b.val := fun h e => h (Fin.eq_of_val_eq e)
      rw [chi_rel h hn]
      cases ep_vals (v hne.1) (v hne.2.1) (v hne.2.2) with
      | inl e => rw [e]; exact fun e => absurd e (by decide)
      | inr e => rw [e]; exact fun e => absurd e (by decide)
  · intro hc
    cases hn : nb x y z with
    | false => rfl
    | true => exact absurd (chi_nb (H.weak x y z hn) hn) hc

theorem chi_same (x z : Fin n) : chi V nb x x z = 0 := chi_nb (H.weak _ _ _ (H.same x z)) (H.same x z)
theorem chi_same13 (x y : Fin n) : chi V nb x y x = 0 := by rw [chi23 H, chi_same H]; rfl
theorem chi_same23 (x y : Fin n) : chi V nb y x x = 0 := by
  have h : nb y x x = true := by rw [← H.s12, ← H.s23]; exact H.same x y
  exact chi_nb (H.weak _ _ _ h) h

def GPat (V : Fin n → V3 Int) (nb : Fin n → Fin n → Fin n → Bool) (x a b c d : Fin n) : Prop :=
  GPSign (chi V nb x a b * chi V nb x c d) (-(chi V nb x a c * chi V nb x b d)) (chi V nb x a d * chi V nb x b c)

theorem GPat.bc {x a b c d : Fin n} (h : GPat V nb x a b c d) : GPat V nb x a c b d := by
  have h1 := h.swap12.neg
  unfold GPat
  rw [chi23 H x b c]
  have nn : ∀ t : Int, - -t = t := fun t => ring1 t (fun t => .neg (.neg t)) (fun t => t) rfl
  rw [nn] at h1
  have e : chi V nb x a d * -(chi V nb x b c) = -(chi V nb x a d * chi V nb x b c) := zmul_neg _ _
  rw [e]; exact h1
theorem GPat.ab {x a b c d : Fin n} (h : GPat V nb x a b c d) : GPat V nb x b a c d := by

  have h1 := h.swap23.neg
  unfold GPat
  rw [chi23 H x a b]
  have nn : ∀ t : Int, - -t = t := fun t => ring1 t (fun t => .neg (.neg t)) (fun t => t) rfl
  rw [nn] at h1
  rw [zneg_mul, zmul_comm (chi V nb x b c), zmul_comm (chi V nb x b d)]; exact h1
theorem GPat.cd {x a b c d : Fin n} (h : GPat V nb x a b c d) : GPat V nb x a b d c := by
  have h1 := h.swap23.neg
  unfold GPat
  rw [chi23 H x c d]
  have nn : ∀ t : Int, - -t = t := fun t => ring1 t (fun t => .neg (.neg t)) (fun t => t) rfl
  rw [nn] at h1
  rw [zmul_neg]; exact h1

omit H in

theorem gp0 {a b c : Int} (ha : a = 0) (hb : b = 0) (hc : c = 0) : GPSign a b c := Or.inl ⟨ha, hb, hc⟩

theorem gp_xa (x b c d : Fin n) : GPat V nb x x b c d := by
  unfold GPat
  rw [chi_same H, chi_same H, chi_same H, zzero_mul, zzero_mul, zzero_mul]; exact gp0 rfl rfl rfl
theorem gp_ab (x a c d : Fin n) : GPat V nb x a a c d := by
  unfold GPat
  rw [chi_same23 H, zzero_mul, zmul_comm (chi V nb x a d)]
  have v := chi_vals H
  have pm : ∀ s t : Int, (s = -1 ∨ s = 0 ∨ s = 1) → (t = -1 ∨ t = 0 ∨ t = 1) → GPSign 0 (-(s * t)) (s * t) := by
    intro s t hs ht
    cases hs with
    | inl hs => cases ht with
      | inl ht => rw [hs, ht]; exact Or.inr ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
      | inr ht => cases ht with
        | inl ht => rw [hs, ht]; exact Or.inl ⟨rfl, rfl, rfl⟩
        | inr ht => rw [hs, ht]; exact Or.inr ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
    | inr hs => cases hs with
      | inl hs => rw [hs, zzero_mul]; exact Or.inl ⟨rfl, rfl, rfl⟩
      | inr hs => cases ht with
        | inl ht => rw [hs, ht]; exact Or.inr ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
        | inr ht => cases ht with
          | inl ht => rw [hs, ht]; exact Or.inl ⟨rfl, rfl, rfl⟩
          | inr ht => rw [hs, ht]; exact Or.inr ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
  exact pm _ _ (v _ _ _) (v _ _ _)

theorem gp_rel {x a b c d : Fin n} (hn : nb x a b = false) (h0 : dZ (V x) (V a) (V b) = 0)
    (hcx : c ≠ x) (hca : c ≠ a) (hcb : c ≠ b) (hdx : d ≠ x) (hda : d ≠ a) (hdb : d ≠ b) :
    GPat V nb x a b c d := by
  have hn' : nb x b a = false := by rw [H.s23]; exact hn
  have h0' : dZ (V x) (V b) (V a) = 0 := by rw [dZ23, h0]; rfl
  have xac := H.hyp x a b c hn h0 hcx hca hcb
  have xad := H.hyp x a b d hn h0 hdx hda hdb
  have xbc := H.hyp x b a c hn' h0' hcx hcb hca
  have xbd := H.hyp x b a d hn' h0' hdx hdb hda
  have gid := gp_id (V x) (V a) (V b) (V c) (V d)
  rw [h0, zzero_mul, zzero_add] at gid
  unfold GPat
  rw [chi_det xac, chi_det xad, chi_det xbc, chi_det xbd, ← sgn_mul, ← sgn_mul, ← sgn_neg]
  have h2 := gp_of_sum (a := 0) (by rw [zzero_add]; exact gid)
  cases h2 with
  | inl h => exact absurd h.2.2 (sgn_ne (zmul_ne_zero xad xbc))
  | inr h =>
    have f : ∀ v : Int, v ≠ 0 → ∀ s t : Int, (sgn 0 = v ∨ s = v ∨ t = v) → (s = v ∨ t = v) := fun v hv s t h =>
      h.elim (fun h => absurd h.symm hv) id
    exact Or.inr ⟨Or.inr (f 1 (by decide) _ _ h.1), Or.inr (f (-1) (by decide) _ _ h.2)⟩

theorem chi_gp (x a b c d : Fin n) : GPat V nb x a b c d := by
  cases fin_dec a x with
  | inl e => rw [e]; exact gp_xa H x b c d
  | inr ax =>
  cases fin_dec b x with
  | inl e => rw [e]; exact (gp_xa H x a c d).ab H
  | inr bx =>
  cases fin_dec c x with
  | inl e => rw [e]; exact ((gp_xa H x a b d).ab H).bc H
  | inr cx =>
  cases fin_dec d x with
  | inl e => rw [e]; exact (((gp_xa H x a b c).ab H).bc H).cd H
  | inr dx =>
  cases fin_dec a b with
  | inl e => rw [e]; exact gp_ab H x b c d
  | inr ab =>
  cases fin_dec a c with
  | inl e => rw [e]; exact (gp_ab H x c b d).bc H
  | inr ac =>
  cases fin_dec a d with
  | inl e => rw [e]; exact ((gp_ab H x d b c).bc H).cd H
  | inr ad =>
  cases fin_dec b c with
  | inl e => rw [e]; exact ((gp_ab H x c a d).bc H).ab H
  | inr bc =>
  cases fin_dec b d with
  | inl e => rw [e]; exact (((gp_ab H x d a c).bc H).ab H).cd H
  | inr bd =>
  cases fin_dec c d with
  | inl e => rw [e]; exact (((gp_ab H x d a b).bc H).ab H).cd H |>.bc H
  | inr cd =>

  have rel : ∀ y z, (nb x y z = false ∧ dZ (V x) (V y) (V z) = 0) ∨
      chi V nb x y z = sgn (dZ (V x) (V y) (V z)) := fun y z => by
    cases Int.decEq (dZ (V x) (V y) (V z)) 0 with
    | isFalse h => exact Or.inr (chi_det h)
    | isTrue h => cases hn : nb x y z with
      | false => exact Or.inl ⟨rfl, h⟩
      | true => rw [chi_nb h hn, h]; exact Or.inr rfl
  cases rel a b with
  | inl r => exact gp_rel H r.1 r.2 cx ac.symm bc.symm dx ad.symm bd.symm
  | inr r1 =>
  cases rel c d with
  | inl r => exact ((((gp_rel H r.1 r.2 ax ac ad bx bc bd).bc H).ab H).cd H).bc H
  | inr r2 =>
  cases rel a c with
  | inl r => exact (gp_rel H r.1 r.2 bx ab.symm bc dx ad.symm cd.symm).bc H
  | inr r3 =>
  cases rel b d with
  | inl r => exact (((gp_rel H r.1 r.2 ax ab ad cx bc.symm cd).bc H).ab H).cd H |>.cd H |>.bc H |>.bc H |>.cd H
  | inr r4 =>
  cases rel a d with
  | inl r => exact ((gp_rel H r.1 r.2 bx ab.symm bd cx ac.symm cd).bc H).cd H
  | inr r5 =>
  cases rel b c with
  | inl r => exact ((gp_rel H r.1 r.2 ax ab ac dx bd.symm cd.symm).bc H).ab H |>.bc H |>.bc H
  | inr r6 =>
  unfold GPat
  rw [r1, r2, r3, r4, r5, r6, ← sgn_mul, ← sgn_mul, ← sgn_mul, ← sgn_neg]
  exact gp_of_sum (gp_id _ _ _ _ _)

end
end SignP
