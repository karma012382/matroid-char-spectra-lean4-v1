import SignP.Word
set_option genInjectivity false
set_option genCtorIdx false
namespace SignP
open LiftP DesignKit

section
variable {p : Nat} {w : List Stp}

theorem progW_gen (hp : IsPrime p) (hw : WOK p w) {K : Type} (F : DField K) (h : F.ofInt p = F.zero) :
    (progW w).Gen F.toCR (vF F.toCR w) := by
  intro g hg
  show (cyW w g).gen F.toCR (vF F.toCR w)
  cases g_cases hg with
  | inl h' =>
    obtain ⟨s, hs, _⟩ := h'
    rw [cyW_some hs]
    cases s with
    | D => exact fun _ => ⟨small_ne hp F h (n := 2) (Nat.succ_pos _) (hw.dbl g hs).2, small_ne hp F h (vl_pos w g) (hw.dbl g hs).1⟩
    | S =>
      intro e
      have e0 : g = 0 := Nat.succ.inj e
      subst e0
      have h3 := hw.inc hs
      exact ⟨small_ne hp F h (n := 2) (Nat.succ_pos _) h3, small_ne hp F h (n := 1) (Nat.succ_pos _) (Nat.lt_of_succ_lt h3)⟩
    | C => trivial
  | inr h' => cases h' with
    | inl e => rw [e, cyW_end]; trivial
    | inr e =>
      rw [e, cyW_last]
      show F.ofInt 1 ≠ F.ofInt 0
      rw [F.ofInt_one, F.toCR.ofInt_zero]; exact F.one_ne

theorem rep_word (hp : IsPrime p) (hw : WOK p w) {K : Type} (F : DField K) (h : F.ofInt p = F.zero) {m : Nat} (hm : AtLeast K m)
    (hN : C2 (nP (progW w)) + C3 (nP (progW w)) < m) :
    ∃ v : Fin (nP (progW w)) → V3 K, ∀ x y z, nbF (progW w) x y z = false ↔ det3 F.toCR.op (v x) (v y) (v z) ≠ F.zero := by
  obtain ⟨κ, hκ⟩ := place_all (DField.dm F) F.one_ne (progW_idx w) (progW_val F.toCR (by rw [hw.last]; exact h)) (progW_gen hp hw F h) hm hN
  exact ⟨fun x => vecL F.toCR κ (pt (progW w) x.val), hκ⟩

theorem word_rep_ex (hp : IsPrime p) (hw : WOK p w) : ∃ (K : Type) (F : DField K) (v : Fin (nP (progW w)) → V3 K),
    ∀ x y z, nbF (progW w) x y z = false ↔ det3 F.toCR.op (v x) (v y) (v z) ≠ F.zero := by
  obtain ⟨k, K, F, hk, hc, h0⟩ := exists_big hp (C2 (nP (progW w)) + C3 (nP (progW w)))
  obtain ⟨v, hv⟩ := rep_word hp hw F h0 (hc.atLeast (Nat.le_refl _)) hk
  exact ⟨K, F, v, hv⟩

theorem word_nonempty (w : List Stp) : ∃ x y z, nbF (progW w) x y z = false := by
  obtain ⟨x, hx⟩ := pt_sur (P := progW w) (x := .O) trivial
  obtain ⟨y, hy⟩ := pt_sur (P := progW w) (x := .A 0 true) (Nat.succ_pos _)
  obtain ⟨z, hz⟩ := simple_nb (P := progW w) (Nat.succ_pos _) (Nat.succ_pos _) (x := x) (y := y)
    (fun e => ty_ne (x := .O) (y := .A 0 true) (by show 0 ≠ 1; decide) (by rw [← hx, ← hy, e]))
  exact ⟨x, y, z, hz⟩

end

def Mp (p : Nat) (hp : IsPrime p) : Mat3 (Np p) :=
  Mat3.ofRep (fun x y z => nbF (progW (wordP p)) x y z = false) (word_rep_ex hp (wordP_ok hp.1)) (word_nonempty _)

section
variable {p : Nat} (hp : IsPrime p)

theorem Mp_simple : Simple (Mp p hp) := fun _ _ h => simple_nb (Nat.succ_pos _) (Nat.succ_pos _) h

theorem Mp_force {K : Type} (F : DField K) (h : RepOver F (Mp p hp)) : F.ofInt p = F.zero := by
  obtain ⟨v, hv⟩ := h
  have e := force_word F (w := wordP p) (V := v) hv
  rw [(wordP_ok hp.1).last] at e; exact e

theorem Mp_rep {K : Type} (F : DField K) (h : F.ofInt p = F.zero) {m : Nat} (hm : AtLeast K m)
    (hN : C2 (Np p) + C3 (Np p) < m) : RepOver F (Mp p hp) := rep_word hp (wordP_ok hp.1) F h hm hN

theorem Mp_prime (hN : C2 (Np p) + C3 (Np p) < p) : RepOver (Zp p hp) (Mp p hp) :=
  Mp_rep hp _ (Zp_char hp) ((Zp_card hp).atLeast (Nat.le_refl _)) hN

theorem Mp_finite : ∃ k, CharOnly p (p ^ (2 ^ k)) (Mp p hp) := by
  obtain ⟨k, K, F, hk, hc, h0⟩ := exists_big hp (C2 (Np p) + C3 (Np p))
  exact ⟨k, fun _ F' h => Mp_force hp F' h, K, F, hc, h0, Mp_rep hp F h0 (hc.atLeast (Nat.le_refl _)) hk⟩

theorem Mp_iff {K : Type} (F : DField K) {m : Nat} (hm : AtLeast K m) (hN : C2 (Np p) + C3 (Np p) < m) :
    RepOver F (Mp p hp) ↔ F.ofInt p = F.zero := ⟨Mp_force hp F, fun h => Mp_rep hp F h hm hN⟩

theorem int_atLeast (m : Nat) : AtLeast Int m := ⟨fun i => (i : Int), fun _ _ _ _ h => Int.ofNat.inj h⟩

theorem Mp_orient : Orientable (Mp p hp) := by
  obtain ⟨κ, hκ⟩ := place_pairs (S := intCR) (P := progW (wordP p)) int_dm (by decide) (progW_idx _) (progW_val0 intCR _)
    (int_atLeast (C2 (nP (progW (wordP p))) + 1)) (Nat.lt_succ_self _)
  exact ori_weak hκ _ (fun _ _ _ => Iff.rfl)

theorem C2_le : ∀ n, C2 n ≤ n * n
  | 0 => Nat.le_refl 0
  | n+1 => by
    show n + C2 n ≤ (n+1) * (n+1)
    refine Nat.le_trans (Nat.add_le_add_left (C2_le n) n) ?_
    rw [Nat.succ_mul, Nat.mul_succ, Nat.add_comm n]
    exact Nat.le_add_right _ _
theorem C23_le : ∀ n, C2 n + C3 n ≤ n * n * n
  | 0 => Nat.le_refl 0
  | n+1 => by
    show (n + C2 n) + (C2 n + C3 n) ≤ (n+1) * (n+1) * (n+1)
    have h1 : (n + C2 n) + (C2 n + C3 n) ≤ (n + n * n) + n * n * n :=
      Nat.add_le_add (Nat.add_le_add_left (C2_le n) n) (C23_le n)
    refine Nat.le_trans h1 ?_
    have h2 : n + n * n = (n+1) * n := by rw [Nat.succ_mul, Nat.add_comm]
    have h3 : n * n * n ≤ (n+1) * (n+1) * n := Nat.mul_le_mul_right n (Nat.mul_le_mul (Nat.le_succ n) (Nat.le_succ n))
    rw [h2, Nat.mul_succ, Nat.add_comm]
    exact Nat.add_le_add h3 (Nat.mul_le_mul_left _ (Nat.le_succ n))

theorem cube_lt : ∀ k, (20 * (28 + k) + 13) * (20 * (28 + k) + 13) * (20 * (28 + k) + 13) < 2 ^ (28 + k)
  | 0 => Nat.le_of_ble_eq_true (by decide +kernel)
  | k+1 => by
    have ih := cube_lt k
    show (20 * (28 + k) + 20 + 13) * (20 * (28 + k) + 20 + 13) * (20 * (28 + k) + 20 + 13) < 2 ^ (28 + k) * 2
    have e : 20 * (28 + k) + 20 + 13 = (20 * (28 + k) + 13) + 20 := Nat.add_right_comm _ 20 13
    rw [e]
    have hx : 80 ≤ 20 * (28 + k) + 13 := by
      refine Nat.le_trans ?_ (Nat.le_add_right _ 13)
      refine Nat.le_trans (Nat.le_of_ble_eq_true (by rfl : Nat.ble 80 (20 * 28) = true)) (Nat.mul_le_mul_left 20 (Nat.le_add_right 28 k))
    generalize 20 * (28 + k) + 13 = x at ih hx ⊢
    generalize 2 ^ (28 + k) = t at ih ⊢
    refine Nat.lt_of_le_of_lt (step hx) ?_
    rw [Nat.mul_comm t]
    rw [Nat.mul_comm 2, Nat.mul_comm 2, Nat.mul_two, Nat.mul_two]
    exact Nat.add_lt_add ih ih
where

  step {x : Nat} (h : 80 ≤ x) : (x + 20) * (x + 20) * (x + 20) ≤ 2 * (x * x * x) := by
    obtain ⟨y, e⟩ := Nat.le.dest h
    rw [← e]
    have e2 : 2 * ((80 + y) * (80 + y) * (80 + y)) = (80 + y + 20) * (80 + y + 20) * (80 + y + 20)
        + (y * y * y + 180 * (y * y) + 8400 * y + 24000) :=
      Int.ofNat.inj (ringR intCR (envR (0:Int) [(y:Int)])
        (.mul (.c 2) (.mul (.mul (.add (.c 80) (.v 0)) (.add (.c 80) (.v 0))) (.add (.c 80) (.v 0))))
        (.add (.mul (.mul (.add (.add (.c 80) (.v 0)) (.c 20)) (.add (.add (.c 80) (.v 0)) (.c 20))) (.add (.add (.c 80) (.v 0)) (.c 20)))
          (.add (.add (.add (.mul (.mul (.v 0) (.v 0)) (.v 0)) (.mul (.c 180) (.mul (.v 0) (.v 0)))) (.mul (.c 8400) (.v 0))) (.c 24000)))
        (by decide +kernel))
    rw [e2]; exact Nat.le_add_right _ _

theorem two_pow_le {a : Nat} : ∀ {b}, a ≤ b → 2 ^ a ≤ 2 ^ b
  | 0, h => by rw [Nat.le_antisymm h (Nat.zero_le _)]; exact Nat.le_refl _
  | b+1, h => by
    cases Nat.eq_or_lt_of_le h with
    | inl e => rw [e]; exact Nat.le_refl _
    | inr h => exact Nat.le_trans (two_pow_le (Nat.le_of_lt_succ h)) (by
        show 2 ^ b ≤ 2 ^ b * 2
        rw [Nat.mul_two]; exact Nat.le_add_right _ _)

theorem Mp_large (h : 2 ^ 28 ≤ p) : RepOver (Zp p hp) (Mp p hp) := by
  apply Mp_prime hp
  obtain ⟨h1, h2⟩ := lg_spec (ppos hp)
  have h3 : 28 ≤ lg p := by
    cases Nat.lt_or_ge (lg p) 28 with
    | inr h => exact h
    | inl hl => exact absurd (Nat.lt_of_lt_of_le h2 (two_pow_le hl)) (Nat.not_lt_of_le h)
  obtain ⟨k, hk⟩ := Nat.le.dest h3
  have h4 := cube_lt k
  rw [hk] at h4
  have hn := Np_le hp.1
  exact Nat.lt_of_le_of_lt (C23_le _) (Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul hn hn) hn) (Nat.lt_of_lt_of_le h4 h1))

end
end SignP
