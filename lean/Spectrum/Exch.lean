import SignP.Axis2
set_option genInjectivity false
set_option genCtorIdx false
namespace Spectrum
open SignP LiftP DesignKit

theorem dZ_same (u w : V3 Int) : dZ u u w = 0 := det_same12 intCR u w
theorem dZ_same13 (u w : V3 Int) : dZ u w u = 0 := by rw [dZ23, dZ_same]; rfl
theorem dZ_rot {u v w : V3 Int} (h : dZ u v w = 0) : dZ v w u = 0 := by rw [dZ23, dZ12, h]; rfl
theorem dZ_ex (a b c x y z : V3 Int) :
    dZ a b c * dZ x y z = dZ a y z * dZ x b c + dZ b y z * dZ a x c + dZ c y z * dZ a b x := det_ex_id intCR a b c x y z

theorem dZ_line {a b c x y z : V3 Int} (h : dZ x y z ≠ 0) (ha : dZ a y z = 0) (hb : dZ b y z = 0) (hc : dZ c y z = 0) :
    dZ a b c = 0 := by
  have e := dZ_ex a b c x y z
  rw [ha, hb, hc, zzero_mul, zzero_mul, zzero_mul] at e
  exact (zmul_eq_zero e).elim id (fun h' => absurd h' h)

section
variable {n : Nat} {V : Fin n → V3 Int} {nb : Fin n → Fin n → Fin n → Bool} (H : RelaxOK V nb)
include H

theorem nb_rot (x y z : Fin n) : nb y z x = nb x y z := by rw [H.s23, H.s12]
theorem nb_rot' (x y z : Fin n) : nb z x y = nb x y z := by rw [H.s12, H.s23]
theorem nb_rev (x y z : Fin n) : nb z y x = nb x y z := by rw [H.s12, nb_rot H]

theorem relax_mem {x y z w : Fin n} (h : nb x y z = false) (h0 : dZ (V x) (V y) (V z) = 0)
    (hw : dZ (V x) (V y) (V w) = 0) : w = x ∨ w = y ∨ w = z := by
  cases fin_dec w x with
  | inl e => exact Or.inl e
  | inr nx => cases fin_dec w y with
    | inl e => exact Or.inr (Or.inl e)
    | inr ny => cases fin_dec w z with
      | inl e => exact Or.inr (Or.inr e)
      | inr nz => exact absurd hw (H.hyp x y z w h h0 nx ny nz)

theorem relax_exch {x y z a b c : Fin n} (h1 : nb x y z = false) (h2 : nb a b c = false) :
    nb a y z = false ∨ nb b y z = false ∨ nb c y z = false := by
  cases ha : nb a y z with
  | false => exact Or.inl rfl
  | true => cases hb : nb b y z with
    | false => exact Or.inr (Or.inl rfl)
    | true => cases hc : nb c y z with
      | false => exact Or.inr (Or.inr rfl)
      | true =>
        exfalso
        have wa := H.weak _ _ _ ha
        have wb := H.weak _ _ _ hb
        have wc := H.weak _ _ _ hc
        have n1 := H.ne h1
        have n2 := H.ne h2
        cases Int.decEq (dZ (V x) (V y) (V z)) 0 with
        | isTrue h0 =>
          have key : ∀ w, nb w y z = true → w = y ∨ w = z := fun w hw => by
            have h3 : dZ (V y) (V z) (V w) = 0 := dZ_rot (H.weak _ _ _ hw)
            have h4 : nb y z x = false := (nb_rot H x y z).trans h1
            cases relax_mem H h4 (dZ_rot h0) h3 with
            | inl e => exact Or.inl e
            | inr h => cases h with
              | inl e => exact Or.inr e
              | inr e => rw [e] at hw; exact (btf hw h1).elim
          cases key a ha with
          | inl ea => cases key b hb with
            | inl eb => exact n2.1 (ea.trans eb.symm)
            | inr eb => cases key c hc with
              | inl ec => exact n2.2.1 (ea.trans ec.symm)
              | inr ec => exact n2.2.2 (eb.trans ec.symm)
          | inr ea => cases key b hb with
            | inr eb => exact n2.1 (ea.trans eb.symm)
            | inl eb => cases key c hc with
              | inr ec => exact n2.2.1 (ea.trans ec.symm)
              | inl ec => exact n2.2.2 (eb.trans ec.symm)
        | isFalse h0 =>
          have d0 := dZ_line h0 wa wb wc
          have dy := dZ_line (c := V y) h0 wa wb (dZ_same _ _)
          have dz := dZ_line (c := V z) h0 wa wb (dZ_same13 _ _)
          have my := relax_mem H h2 d0 dy
          have mz := relax_mem H h2 d0 dz
          rcases my with e | e | e <;> rcases mz with e' | e' | e' <;> subst e <;> subst e'
          · exact n1.2.2 rfl
          · exact btf ((nb_rot' H _ _ _).symm.trans hc) h2
          · exact btf ((H.s12 _ _ _).symm.trans hb) h2
          · exact btf ((nb_rev H _ _ _).symm.trans hc) h2
          · exact n1.2.2 rfl
          · exact btf ha h2
          · exact btf ((nb_rot H _ _ _).symm.trans hb) h2
          · exact btf ((H.s23 _ _ _).symm.trans ha) h2
          · exact n1.2.2 rfl

end

section
variable (P : Prog) (HI : P.Idx) (hG : 0 < P.G)

theorem weakInt (HI : P.Idx) : ∃ κ, Weak intCR P κ :=
  place_pairs (S := intCR) (P := P) int_dm (by decide) HI (progW_val0 intCR P)
    (int_atLeast (C2 (nP P) + 1)) (Nat.lt_succ_self _)

def MP : Mat3 (nP P) where
  B x y z := nbF P x y z = false
  swap12 h := (nb12 P _ _ _).trans h
  swap23 h := (nb23 P _ _ _).trans h
  ne12 h e := by rw [e] at h; exact btf (nb_same P _ _) h
  nonempty := by
    obtain ⟨x, hx⟩ := pt_sur (P := P) (x := .O) trivial
    obtain ⟨y, hy⟩ := pt_sur (P := P) (x := .A 0 true) HI.1
    obtain ⟨z, hz⟩ := simple_nb (P := P) HI.1 hG (x := x) (y := y)
      (fun e => ty_ne (x := .O) (y := .A 0 true) (by show 0 ≠ 1; decide) (by rw [← hx, ← hy, e]))
    exact ⟨x, y, z, hz⟩
  exch h1 h2 := by
    obtain ⟨κ, hκ⟩ := weakInt P HI
    exact relax_exch (relax_weak hκ) h1 h2

theorem MP_simple : Simple (MP P HI hG) := fun _ _ h => simple_nb HI.1 hG h

theorem MP_orient : Orientable (MP P HI hG) := by
  obtain ⟨κ, hκ⟩ := weakInt P HI
  exact ori_weak hκ _ (fun _ _ _ => Iff.rfl)

theorem MP_rep {K : Type} (F : DField K) {v : Nat → K} (HV : P.Val F.toCR v) (Hg : P.Gen F.toCR v) {m : Nat}
    (hm : AtLeast K m) (hN : C2 (nP P) + C3 (nP P) < m) : RepOver F (MP P HI hG) := by
  obtain ⟨κ, hκ⟩ := place_all (DField.dm F) F.one_ne HI HV Hg hm hN
  exact ⟨fun x => vecL F.toCR κ (pt P x.val), hκ⟩

theorem MP_exact {K : Type} (F : DField K) (h : RepOver F (MP P HI hG)) : ∃ κ, Exact F.toCR P κ := by
  obtain ⟨V, hV⟩ := h
  obtain ⟨W, hW⟩ := lrep_of hV
  exact normal_form HI hG hW

end
end Spectrum
