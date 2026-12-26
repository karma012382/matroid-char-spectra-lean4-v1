import DesignKit.RCW
set_option genInjectivity false
set_option genCtorIdx false
namespace DesignKit

structure IsHadamard (H : Nat → Nat → Int) (n : Nat) : Prop where
  entry : ∀ i j, i < n → j < n → H i j = 1 ∨ H i j = -1
  orth : ∀ i i', i < n → i' < n → S n (fun j => H i j * H i' j) = (n:Int) * dl i i'

def IsNormalized (H : Nat → Nat → Int) (n : Nat) : Prop :=
  (∀ i, i < n → H i 0 = 1) ∧ ∀ j, j < n → H 0 j = 1

theorem pm_sq {a : Int} (h : a = 1 ∨ a = -1) : a * a = 1 := by
  cases h with
  | inl e => rw [e]; rfl
  | inr e => rw [e]; rfl

theorem pm_mul {a b : Int} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by
  cases ha with
  | inl e => rw [e, Int.one_mul]; exact hb
  | inr e =>
    cases hb with
    | inl e' => rw [e, e']; exact Or.inr rfl
    | inr e' => rw [e, e']; exact Or.inl rfl

theorem IsHadamard.transpose {H : Nat → Nat → Int} {n : Nat} (h : IsHadamard H n) :
    IsHadamard (fun i j => H j i) n where
  entry := fun i j hi hj => h.entry j i hj hi
  orth := fun i i' hi hi' => by
    have hn : (n:Int) ≠ 0 := zcast_ne_zero (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)
    exact left_inv_of_right_inv (M := H) (N := fun i j => H j i) hn h.orth i i' hi hi'

theorem hadamard_normalize {H : Nat → Nat → Int} {n : Nat} (h : IsHadamard H n) :
    IsHadamard (fun i j => H i j * H i 0 * (H 0 j * H 0 0)) n ∧
      IsNormalized (fun i j => H i j * H i 0 * (H 0 j * H 0 0)) n := by
  have pos : ∀ {i}, i < n → 0 < n := fun hi => Nat.lt_of_le_of_lt (Nat.zero_le _) hi
  refine ⟨⟨fun i j hi hj => ?_, fun i i' hi hi' => ?_⟩, fun i hi => ?_, fun j hj => ?_⟩
  · exact pm_mul (pm_mul (h.entry i j hi hj) (h.entry i 0 hi (pos hi)))
      (pm_mul (h.entry 0 j (pos hi) hj) (h.entry 0 0 (pos hi) (pos hi)))
  · have e : S n (fun j => H i j * H i 0 * (H 0 j * H 0 0) * (H i' j * H i' 0 * (H 0 j * H 0 0)))
        = H i 0 * H i' 0 * S n (fun j => H i j * H i' j) := by
      rw [← S_mul]
      apply S_congr
      intro j hj
      have h1 := pm_sq (pm_mul (h.entry 0 j (pos hi) hj) (h.entry 0 0 (pos hi) (pos hi)))
      exact lc1 h1 (H i 0 * H i' 0 * (H i j * H i' j))
        (ring5 (H i j) (H i' j) (H i 0) (H i' 0) (H 0 j * H 0 0)
          (fun a b c d e => a * c * e * (b * d * e) - c * d * (a * b))
          (fun a b c d e => c * d * (a * b) * (e * e - 1)) rfl)
    rw [e, h.orth i i' hi hi']
    by_cases hii : i = i'
    · rw [← hii, dl_self, pm_sq (h.entry i 0 hi (pos hi)), Int.one_mul]
    · rw [dl_ne hii, zmul_zero, zmul_zero]
  · have h1 := pm_sq (h.entry i 0 hi (pos hi))
    have h2 := pm_sq (h.entry 0 0 (pos hi) (pos hi))
    show H i 0 * H i 0 * (H 0 0 * H 0 0) = 1
    rw [h1, h2]; rfl
  · have h1 := pm_sq (h.entry 0 j (pos hj) hj)
    have h2 := pm_sq (h.entry 0 0 (pos hj) (pos hj))
    show H 0 j * H 0 0 * (H 0 j * H 0 0) = 1
    rw [pm_sq (pm_mul (h.entry 0 j (pos hj) hj) (h.entry 0 0 (pos hj) (pos hj)))]

theorem hadamard_exists_iff_normalized (n : Nat) :
    (∃ H, IsHadamard H n) ↔ ∃ H, IsHadamard H n ∧ IsNormalized H n :=
  ⟨fun ⟨_, h⟩ => ⟨_, hadamard_normalize h⟩, fun ⟨H, h, _⟩ => ⟨H, h⟩⟩

noncomputable def posB : Int → Bool
  | Int.ofNat _ => true
  | Int.negSucc _ => false

noncomputable def sgB : Bool → Int
  | true => 1
  | false => -1

theorem two_ind_pos {a : Int} (h : a = 1 ∨ a = -1) : 2 * ind (posB a) = 1 + a := by
  cases h with
  | inl e => rw [e]; rfl
  | inr e => rw [e]; rfl
theorem two_ind_neg {a : Int} (h : a = 1 ∨ a = -1) : 2 * ind (!(posB a)) = 1 - a := by
  cases h with
  | inl e => rw [e]; rfl
  | inr e => rw [e]; rfl
theorem sgB_pos {a : Int} (h : a = 1 ∨ a = -1) : sgB (posB a) = a := by
  cases h with
  | inl e => rw [e]; rfl
  | inr e => rw [e]; rfl
theorem posB_sg (b : Bool) : posB (sgB b) = b := by cases b <;> rfl
theorem sgB_pm (b : Bool) : sgB b = 1 ∨ sgB b = -1 := by
  cases b with
  | true => exact Or.inl rfl
  | false => exact Or.inr rfl
theorem sgB_ind (b : Bool) : sgB b = 2 * ind b - 1 := by cases b <;> rfl

theorem agree_three {x y z : Int} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) (hz : z = 1 ∨ z = -1) :
    4 * (ind (posB x && posB y && posB z) + ind (!(posB x) && !(posB y) && !(posB z)))
      = 1 + x * y + y * z + x * z := by
  cases hx with
  | inl ex =>
    cases hy with
    | inl ey =>
      cases hz with
      | inl ez => rw [ex, ey, ez]; rfl
      | inr ez => rw [ex, ey, ez]; rfl
    | inr ey =>
      cases hz with
      | inl ez => rw [ex, ey, ez]; rfl
      | inr ez => rw [ex, ey, ez]; rfl
  | inr ex =>
    cases hy with
    | inl ey =>
      cases hz with
      | inl ez => rw [ex, ey, ez]; rfl
      | inr ez => rw [ex, ey, ez]; rfl
    | inr ey =>
      cases hz with
      | inl ez => rw [ex, ey, ez]; rfl
      | inr ez => rw [ex, ey, ez]; rfl

theorem three_rows {H : Nat → Nat → Int} {n p q r : Nat} (h : IsHadamard H n) (hp : p < n)
    (hq : q < n) (hr : r < n) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    S n (fun j => 1 + H p j * H q j + H q j * H r j + H p j * H r j) = n := by
  rw [S_add, S_add, S_add, S_const, h.orth p q hp hq, h.orth q r hq hr, h.orth p r hp hr,
    dl_ne hpq, dl_ne hqr, dl_ne hpr]
  exact ring1 (n:Int) (fun n => n * 1 + n * 0 + n * 0 + n * 0) (fun n => n) rfl

theorem hadamard_order {H : Nat → Nat → Int} {n : Nat} (h : IsHadamard H n) (hn : 3 ≤ n) : 4 ∣ n := by
  have h0 : 0 < n := Nat.lt_of_lt_of_le (Nat.succ_pos 2) hn
  have h1 : 1 < n := Nat.lt_of_lt_of_le (by decide) hn
  have h2 : 2 < n := hn
  refine ⟨cnt n (fun j => posB (H 0 j) && posB (H 1 j) && posB (H 2 j))
    + cnt n (fun j => !(posB (H 0 j)) && !(posB (H 1 j)) && !(posB (H 2 j))), ?_⟩
  apply zcast_inj
  rw [Int.natCast_mul, Int.natCast_add, cnt_S, cnt_S, ← S_add, ← three_rows h h0 h1 h2 (by decide)
    (by decide) (by decide)]
  show _ = 4 * _
  rw [← S_mul]
  exact S_congr (fun j hj => (agree_three (h.entry 0 j h0 hj) (h.entry 1 j h1 hj)
    (h.entry 2 j h2 hj)).symm)

noncomputable def core (H : Nat → Nat → Int) : Nat → Nat → Bool := fun p j => posB (H (p+1) (j+1))

noncomputable def border (A : Nat → Nat → Bool) : Nat → Nat → Int
  | 0, _ => 1
  | _+1, 0 => 1
  | p+1, j+1 => sgB (A p j)

theorem border_zero (A : Nat → Nat → Bool) (j : Nat) : border A 0 j = 1 := rfl
theorem core_border (A : Nat → Nat → Bool) (p j : Nat) : core (border A) p j = A p j := posB_sg _
theorem border_core {H : Nat → Nat → Int} {n : Nat} (h : IsHadamard H n) (hN : IsNormalized H n) :
    ∀ i j, i < n → j < n → border (core H) i j = H i j
  | 0, j, _, hj => (hN.2 j hj).symm
  | i+1, 0, hi, _ => (hN.1 (i+1) hi).symm
  | i+1, j+1, hi, hj => sgB_pos (h.entry (i+1) (j+1) hi hj)

theorem row_core_sum {H : Nat → Nat → Int} {n p : Nat} (h : IsHadamard H (n+1))
    (hN : IsNormalized H (n+1)) (hp : p < n) : S n (fun j => H (p+1) (j+1)) = -1 := by
  have h1 := h.orth (p+1) 0 (Nat.succ_lt_succ hp) (Nat.succ_pos n)
  rw [dl_ne (Nat.ne_of_gt (Nat.succ_pos p)), zmul_zero, S_head, hN.1 (p+1) (Nat.succ_lt_succ hp),
    hN.1 0 (Nat.succ_pos n), S_congr (fun j hj => by
      rw [hN.2 (j+1) (Nat.succ_lt_succ hj), zmul_one])] at h1
  exact lc1 h1 1 (ring1 (S n (fun j => H (p+1) (j+1))) (fun s => s - -1) (fun s => 1 * (1 * 1 + s - 0)) rfl)

theorem design_of_hadamard {H : Nat → Nat → Int} {m : Nat} (h : IsHadamard H (4*m+4))
    (hN : IsNormalized H (4*m+4)) : IsBIBD (core H) (4*m+3) (4*m+3) (2*m+1) (2*m+1) m := by

  have row : ∀ {H : Nat → Nat → Int}, IsHadamard H (4*m+4) → IsNormalized H (4*m+4) → ∀ p, p < 4*m+3 →
      cnt (4*m+3) (fun j => posB (H (p+1) (j+1))) = 2*m+1 := by
    intro H h hN p hp
    apply zcast_inj
    apply zmul_left_cancel (a := 2) (by decide)
    rw [cnt_S, ← S_mul, S_congr (fun j hj =>
      two_ind_pos (h.entry (p+1) (j+1) (Nat.succ_lt_succ hp) (Nat.succ_lt_succ hj))), S_add, S_const,
      row_core_sum h hN hp]
    exact ring1 (m:Int) (fun m => (4*m+3) * 1 + -1) (fun m => 2 * (2*m+1)) rfl
  refine { size_eq := fun j hj => ?_, joint_eq := fun p q hp hq hpq => ?_, deg_eq := fun p hp => ?_ }
  · exact row h.transpose ⟨hN.2, hN.1⟩ j hj
  · apply zcast_inj
    apply zmul_left_cancel (a := 4) (by decide)
    rw [joint_S, ← S_mul]
    have e : ∀ j, j < 4*m+3 → 4 * (ind (core H p j) * ind (core H q j))
        = 1 + H (p+1) (j+1) + H (q+1) (j+1) + H (p+1) (j+1) * H (q+1) (j+1) := by
      intro j hj
      have h1 := two_ind_pos (h.entry (p+1) (j+1) (Nat.succ_lt_succ hp) (Nat.succ_lt_succ hj))
      have h2 := two_ind_pos (h.entry (q+1) (j+1) (Nat.succ_lt_succ hq) (Nat.succ_lt_succ hj))
      have h3 : 4 * (ind (core H p j) * ind (core H q j))
          = 2 * ind (posB (H (p+1) (j+1))) * (2 * ind (posB (H (q+1) (j+1)))) :=
        ring2 (ind (core H p j)) (ind (core H q j)) (fun a b => 4 * (a * b)) (fun a b => 2 * a * (2 * b))
          rfl
      rw [h3, h1, h2]
      exact ring2 (H (p+1) (j+1)) (H (q+1) (j+1)) (fun a b => (1 + a) * (1 + b))
        (fun a b => 1 + a + b + a * b) rfl
    have h4 := h.orth (p+1) (q+1) (Nat.succ_lt_succ hp) (Nat.succ_lt_succ hq)
    rw [dl_ne (fun e => hpq (Nat.succ.inj e)), zmul_zero, S_head, hN.1 (p+1) (Nat.succ_lt_succ hp),
      hN.1 (q+1) (Nat.succ_lt_succ hq)] at h4
    rw [S_congr e, S_add, S_add, S_add, S_const, row_core_sum h hN hp, row_core_sum h hN hq]
    exact lc1 h4 1 (ring2 (m:Int) (S (4*m+3) (fun j => H (p+1) (j+1) * H (q+1) (j+1)))
      (fun m s => (4*m+3) * 1 + -1 + -1 + s - 4 * m) (fun m s => 1 * (1 * 1 + s - 0)) rfl)
  · exact row h hN p hp

theorem hadamard_of_design {A : Nat → Nat → Bool} {m : Nat}
    (h : IsBIBD A (4*m+3) (4*m+3) (2*m+1) (2*m+1) m) :
    IsHadamard (border A) (4*m+4) ∧ IsNormalized (border A) (4*m+4) := by
  have rowsum : ∀ p, p < 4*m+3 → S (4*m+3) (fun j => sgB (A p j)) = -1 := by
    intro p hp
    have h1 := zcast_eq (h.deg_eq p hp)
    rw [deg_S] at h1
    rw [S_congr (fun j _ => sgB_ind (A p j)), S_sub, S_mul, S_const, h1]
    exact ring1 (m:Int) (fun m => 2 * (2*m+1) - (4*m+3) * 1) (fun _ => -1) rfl
  refine ⟨⟨fun i j _ _ => ?_, fun i i' hi hi' => ?_⟩, fun i _ => ?_, fun j _ => rfl⟩
  · cases i with
    | zero => exact Or.inl rfl
    | succ i =>
      cases j with
      | zero => exact Or.inl rfl
      | succ j => exact sgB_pm _
  · show S (4*m+3+1) _ = _
    rw [S_head]
    cases i with
    | zero =>
      cases i' with
      | zero =>
        show 1 * 1 + S (4*m+3) (fun _ => 1 * 1) = _
        rw [S_const, dl_self]
        exact ring1 (m:Int) (fun m => 1 * 1 + (4*m+3) * (1 * 1)) (fun m => (4*m+4) * 1) rfl
      | succ q =>
        show 1 * 1 + S (4*m+3) (fun j => 1 * sgB (A q j)) = _
        rw [S_congr (fun j _ => Int.one_mul _), rowsum q (Nat.lt_of_succ_lt_succ hi'),
          dl_ne (Nat.ne_of_lt (Nat.succ_pos q)), zmul_zero]; rfl
    | succ p =>
      have hp := Nat.lt_of_succ_lt_succ hi
      cases i' with
      | zero =>
        show 1 * 1 + S (4*m+3) (fun j => sgB (A p j) * 1) = _
        rw [S_congr (fun j _ => zmul_one _), rowsum p hp, dl_ne (Nat.ne_of_gt (Nat.succ_pos p)),
          zmul_zero]; rfl
      | succ q =>
        have hq := Nat.lt_of_succ_lt_succ hi'
        show 1 * 1 + S (4*m+3) (fun j => sgB (A p j) * sgB (A q j)) = _
        have e : ∀ j, j < 4*m+3 → sgB (A p j) * sgB (A q j)
            = 4 * (ind (A p j) * ind (A q j)) - sgB (A p j) - sgB (A q j) - 1 := by
          intro j _
          rw [sgB_ind, sgB_ind]
          exact ring2 (ind (A p j)) (ind (A q j)) (fun a b => (2*a-1) * (2*b-1))
            (fun a b => 4 * (a * b) - (2*a-1) - (2*b-1) - 1) rfl
        rw [S_congr e, S_sub, S_sub, S_sub, S_mul, ← joint_S, joint_gram h.toIs2Design hp hq,
          h.deg_eq p hp, rowsum p hp, rowsum q hq, S_const]
        by_cases hpq : p = q
        · rw [hpq, dl_self, dl_self]
          exact ring1 (m:Int) (fun m => 1 * 1 + (4 * (1 * (2*m+1 - m) + m) - -1 - -1 - (4*m+3) * 1))
            (fun m => (4*m+4) * 1) rfl
        · rw [dl_ne hpq, dl_ne (fun e => hpq (Nat.succ.inj e))]
          exact ring1 (m:Int) (fun m => 1 * 1 + (4 * (0 * (2*m+1 - m) + m) - -1 - -1 - (4*m+3) * 1))
            (fun m => (4*m+4) * 0) rfl
  · cases i with
    | zero => rfl
    | succ i => rfl

noncomputable def threeA (H : Nat → Nat → Int) (N : Nat) : Nat → Nat → Bool := fun p c =>
  if c < N then posB (H p (c+1)) else !(posB (H p (c-N+1)))

theorem threeA_lt {H : Nat → Nat → Int} {N c : Nat} (h : c < N) (p : Nat) :
    threeA H N p c = posB (H p (c+1)) := ite_eq_left h
theorem threeA_ge (H : Nat → Nat → Int) (N c p : Nat) :
    threeA H N p (N+c) = !(posB (H p (c+1))) := by
  show (if N + c < N then posB (H p (N+c+1)) else !(posB (H p (N+c-N+1)))) = _
  rw [ite_eq_right (Nat.not_lt_of_le (Nat.le_add_right N c)), nadd_sub_cancel_left]

theorem three_design_of_hadamard {H : Nat → Nat → Int} {m : Nat} (h : IsHadamard H (4*m+4))
    (h0 : ∀ i, i < 4*m+4 → H i 0 = 1) :
    IsTDesign (threeA H (4*m+3)) (4*m+4) (4*m+3 + (4*m+3)) 3 (2*m+2) m := by
  apply tdesign_three_iff.2
  have col : ∀ c, c < 4*m+3 → S (4*m+4) (fun p => H p (c+1)) = 0 := by
    intro c hc
    have h1 := h.transpose.orth (c+1) 0 (Nat.succ_lt_succ hc) (Nat.succ_pos _)
    rw [dl_ne (Nat.ne_of_gt (Nat.succ_pos c)), zmul_zero] at h1
    rw [← h1]
    exact S_congr (fun p hp => by
      show H p (c+1) = H p (c+1) * H p 0
      rw [h0 p hp, zmul_one])
  constructor
  · intro j hj
    apply zcast_inj
    apply zmul_left_cancel (a := 2) (by decide)
    rw [size_S, ← S_mul]
    cases Nat.lt_or_ge j (4*m+3) with
    | inl hlt =>
      have e : ∀ p, p < 4*m+4 → 2 * ind (threeA H (4*m+3) p j) = 1 + H p (j+1) := by
        intro p hp
        rw [threeA_lt hlt]; exact two_ind_pos (h.entry p (j+1) hp (Nat.succ_lt_succ hlt))
      rw [S_congr e, S_add, S_const, col j hlt]
      exact ring1 (m:Int) (fun m => (4*m+4) * 1 + 0) (fun m => 2 * (2*m+2)) rfl
    | inr hge =>
      obtain ⟨c, hc⟩ := Nat.le.dest hge
      rw [← hc] at hj ⊢
      have hc' := Nat.lt_of_add_lt_add_left hj
      have e : ∀ p, p < 4*m+4 → 2 * ind (threeA H (4*m+3) p (4*m+3+c)) = 1 - H p (c+1) := by
        intro p hp
        rw [threeA_ge]; exact two_ind_neg (h.entry p (c+1) hp (Nat.succ_lt_succ hc'))
      rw [S_congr e, S_sub, S_const, col c hc']
      exact ring1 (m:Int) (fun m => (4*m+4) * 1 - 0) (fun m => 2 * (2*m+2)) rfl
  · intro p q r hp hq hr hpq hpr hqr
    apply zcast_inj
    apply zmul_left_cancel (a := 4) (by decide)
    have e : (joint3 (threeA H (4*m+3)) (4*m+3 + (4*m+3)) p q r : Int)
        = S (4*m+3) (fun c => ind (posB (H p (c+1)) && posB (H q (c+1)) && posB (H r (c+1)))
          + ind (!(posB (H p (c+1))) && !(posB (H q (c+1))) && !(posB (H r (c+1))))) := by
      rw [joint3, cnt_S, S_split, S_add]
      rw [S_congr (fun c hc => by rw [threeA_lt hc, threeA_lt hc, threeA_lt hc]),
        S_congr (n := 4*m+3) (f := fun c => ind (threeA H (4*m+3) p (4*m+3+c)
          && threeA H (4*m+3) q (4*m+3+c) && threeA H (4*m+3) r (4*m+3+c)))
          (fun c _ => by rw [threeA_ge, threeA_ge, threeA_ge])]
    rw [e, ← S_mul, S_congr (fun c hc => agree_three (h.entry p (c+1) hp (Nat.succ_lt_succ hc))
      (h.entry q (c+1) hq (Nat.succ_lt_succ hc)) (h.entry r (c+1) hr (Nat.succ_lt_succ hc)))]
    have h1 := three_rows h hp hq hr hpq hpr hqr
    have h2 : S (4*m+3+1) (fun j => 1 + H p j * H q j + H q j * H r j + H p j * H r j)
        = ((4*m+4 : Nat) : Int) := h1
    rw [S_head, h0 p hp, h0 q hq, h0 r hr] at h2
    exact lc1 h2 1 (ring2 (m:Int) (S (4*m+3) (fun j => 1 + H p (j+1) * H q (j+1) + H q (j+1) * H r (j+1)
      + H p (j+1) * H r (j+1))) (fun m s => s - 4 * m)
      (fun m s => 1 * (1 + 1 * 1 + 1 * 1 + 1 * 1 + s - (4*m+4))) rfl)

theorem design_of_three_design {A : Nat → Nat → Bool} {m b : Nat} (hm : 0 < m)
    (h : IsTDesign A (4*m+4) b 3 (2*m+2) m) :
    Is2Design (derivedT A (4*m+3) b) (4*m+3) (4*m+3) (2*m+1) m := by
  have h1 : IsTDesign (derivedT A (4*m+3) b) (4*m+3) (cnt b (fun j => A (4*m+3) j)) 2 (2*m+1) m :=
    derivedT_design h
  have h2 := tdesign_two_iff.1 h1
  have hk : 2 ≤ 2*m+1 := Nat.succ_le_succ (Nat.le_trans hm (by
    rw [Nat.two_mul]; exact Nat.le_add_right m m))

  have h3 := pair_count_total (h2.toBIBD hk (Nat.succ_pos _))
  have hb : cnt b (fun j => A (4*m+3) j) = 4*m+3 := by
    have hZ : (cnt b (fun j => A (4*m+3) j) : Int) * ((2*(m:Int)+1) * (2*m))
        = m * ((4*(m:Int)+3) * (4*m+2)) := zcast_eq h3
    apply zcast_inj
    have h5 : ((2*m+1 : Nat) : Int) ≠ 0 := zcast_ne_zero (Nat.succ_pos _)
    have h6 : (m:Int) ≠ 0 := zcast_ne_zero hm
    apply zmul_left_cancel (zmul_ne_zero (zmul_ne_zero h5 h6) (by decide : (2:Int) ≠ 0))
    exact lc1 hZ 1 (ring2 (cnt b (fun j => A (4*m+3) j) : Int) (m:Int)
      (fun c m => (2*m+1) * m * 2 * c - (2*m+1) * m * 2 * (4*m+3))
      (fun c m => 1 * (c * ((2*m+1) * (2*m)) - m * ((4*m+3) * (4*m+2)))) rfl)
  rw [hb] at h2
  exact h2

noncomputable def kron (K H : Nat → Nat → Int) (n : Nat) : Nat → Nat → Int :=
  fun i j => K (i / n) (j / n) * H (i % n) (j % n)

theorem kron_at (K H : Nat → Nat → Int) {n q q' r r' : Nat} (hr : r < n) (hr' : r' < n) :
    kron K H n (n*q+r) (n*q'+r') = K q q' * H r r' := by
  show K ((n*q+r) / n) ((n*q'+r') / n) * H ((n*q+r) % n) ((n*q'+r') % n) = _
  rw [div_eq_of rfl hr, div_eq_of rfl hr', mod_eq_of rfl hr, mod_eq_of rfl hr']

theorem index_split {n a i : Nat} (hi : i < n * a) : ∃ q r, q < a ∧ r < n ∧ i = n * q + r := by
  have hn : 0 < n := by
    apply Nat.pos_of_ne_zero
    intro e; rw [e, Nat.zero_mul] at hi; exact absurd hi (Nat.not_lt_zero _)
  obtain ⟨r, hr, e⟩ := div_spec i hn
  refine ⟨i / n, r, ?_, hr, e⟩
  apply Nat.lt_of_not_le
  intro h
  have h1 : n * a ≤ i := by
    rw [e]; exact Nat.le_trans (Nat.mul_le_mul (Nat.le_refl n) h) (Nat.le_add_right _ _)
  exact Nat.not_lt_of_le h1 hi

theorem hadamard_kron {K H : Nat → Nat → Int} {a n : Nat} (hK : IsHadamard K a)
    (hH : IsHadamard H n) : IsHadamard (kron K H n) (n * a) where
  entry := fun i j hi hj => by
    obtain ⟨q, r, hq, hr, e⟩ := index_split hi
    obtain ⟨q', r', hq', hr', e'⟩ := index_split hj
    rw [e, e', kron_at K H hr hr']
    exact pm_mul (hK.entry q q' hq hq') (hH.entry r r' hr hr')
  orth := fun i i' hi hi' => by
    obtain ⟨q, r, hq, hr, e⟩ := index_split hi
    obtain ⟨q', r', hq', hr', e'⟩ := index_split hi'
    rw [e, e', S_prod n a (fun j => kron K H n (n*q+r) j * kron K H n (n*q'+r') j)]
    have e1 : ∀ x, x < a → S n (fun y => kron K H n (n*q+r) (n*x+y) * kron K H n (n*q'+r') (n*x+y))
        = K q x * K q' x * ((n:Int) * dl r r') := by
      intro x _
      rw [← hH.orth r r' hr hr', ← S_mul]
      exact S_congr (fun y hy => by
        rw [kron_at K H hr hy, kron_at K H hr' hy]
        exact ring4 (K q x) (H r y) (K q' x) (H r' y) (fun a b c d => a * b * (c * d))
          (fun a b c d => a * c * (b * d)) rfl)
    rw [S_congr e1, S_mul_right, hK.orth q q' hq hq']
    have e2 : dl (n*q+r) (n*q'+r') = dl q q' * dl r r' := by
      by_cases h1 : q = q'
      · by_cases h2 : r = r'
        · rw [h1, h2, dl_self, dl_self, dl_self]; rfl
        · rw [dl_ne h2, zmul_zero, dl_ne (fun e => h2 (divmod_unique hr hr' e).2)]
      · rw [dl_ne h1, zzero_mul, dl_ne (fun e => h1 (divmod_unique hr hr' e).1)]
    rw [e2]
    exact ring4 (a:Int) (dl q q') (n:Int) (dl r r') (fun a x n y => a * x * (n * y))
      (fun a x n y => n * a * (x * y)) rfl

noncomputable def had2 : Nat → Nat → Int := border (fun _ _ => false)

noncomputable def hadamardB (H : Nat → Nat → Int) (n : Nat) : Bool :=
  allB n (fun i => allB n (fun j => isZ (H i j * H i j - 1))) &&
    allB n (fun i => allB n (fun i' => isZ (S n (fun j => H i j * H i' j) - (n:Int) * dl i i')))

theorem pm_of_sq {a : Int} (h : a * a = 1) : a = 1 ∨ a = -1 := by
  have h1 : (a - 1) * (a + 1) = 0 :=
    lc1 h 1 (ring1 a (fun a => (a - 1) * (a + 1) - 0) (fun a => 1 * (a * a - 1)) rfl)
  cases zmul_eq_zero h1 with
  | inl e => exact Or.inl (zeq_of_sub e)
  | inr e => exact Or.inr (lc1 e 1 (ring1 a (fun a => a - -1) (fun a => 1 * (a + 1 - 0)) rfl))

theorem hadamardB_spec {H : Nat → Nat → Int} {n : Nat} (h : hadamardB H n = true) :
    IsHadamard H n where
  entry := fun i j hi hj =>
    pm_of_sq (zeq_of_sub (isZ_eq (allB_spec (allB_spec (band_left h) i hi) j hj)))
  orth := fun i i' hi hi' =>
    zeq_of_sub (isZ_eq (allB_spec (allB_spec (band_right h) i hi) i' hi'))

theorem hadamard_one : IsHadamard (fun _ _ => 1) 1 := hadamardB_spec rfl
theorem hadamard_two : IsHadamard had2 2 := hadamardB_spec rfl

noncomputable def sylv : Nat → Nat → Nat → Int
  | 0 => fun _ _ => 1
  | a+1 => kron had2 (sylv a) (2^a)

theorem sylvester : ∀ a, IsHadamard (sylv a) (2^a)
  | 0 => hadamard_one
  | a+1 => hadamard_kron hadamard_two (sylvester a)

theorem sylv_normalized : ∀ a, IsNormalized (sylv a) (2^a)
  | 0 => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | a+1 => by
    have ih := sylv_normalized a
    have hp : 0 < 2^a := Nat.pow_pos (by decide)
    have h0 : ∀ i j, i < 2 → j < 2 → i = 0 ∨ j = 0 → had2 i j = 1 := by
      intro i j _ _ h
      cases i with
      | zero => rfl
      | succ i =>
        cases h with
        | inl e => exact absurd e (Nat.ne_of_gt (Nat.succ_pos i))
        | inr e => rw [e]; rfl
    have e0 : 2^a*0+0 = 0 := rfl
    constructor
    · intro i hi
      obtain ⟨q, r, hq, hr, e⟩ := index_split (n := 2^a) (a := 2) hi
      have := kron_at had2 (sylv a) (q := q) (q' := 0) hr hp
      rw [e]
      show kron had2 (sylv a) (2^a) (2^a*q+r) (2^a*0+0) = 1
      rw [this, h0 q 0 hq (by decide) (Or.inr rfl), ih.1 r hr]; rfl
    · intro j hj
      obtain ⟨q, r, hq, hr, e⟩ := index_split (n := 2^a) (a := 2) hj
      have := kron_at had2 (sylv a) (q := 0) (q' := q) hp hr
      rw [e]
      show kron had2 (sylv a) (2^a) (2^a*0+0) (2^a*q+r) = 1
      rw [this, h0 0 q (by decide) hq (Or.inl rfl), ih.2 r hr]; rfl

theorem sylvester_4 : IsHadamard (sylv 2) 4 := sylvester 2
theorem sylvester_8 : IsHadamard (sylv 3) 8 := sylvester 3
theorem sylvester_16 : IsHadamard (sylv 4) 16 := sylvester 4

theorem sylvester_direct : IsHadamard (sylv 2) 4 ∧ IsHadamard (sylv 3) 8 ∧ IsHadamard (sylv 4) 16 :=
  ⟨hadamardB_spec rfl, hadamardB_spec rfl, hadamardB_spec rfl⟩

theorem sylvester_designs : Is2Design (core (sylv 2)) 3 3 1 0 ∧ Is2Design (core (sylv 3)) 7 7 3 1 ∧
    Is2Design (core (sylv 4)) 15 15 7 3 :=
  ⟨(design_of_hadamard (m := 0) sylvester_4 (sylv_normalized 2)).toIs2Design,
    (design_of_hadamard (m := 1) sylvester_8 (sylv_normalized 3)).toIs2Design,
    (design_of_hadamard (m := 3) sylvester_16 (sylv_normalized 4)).toIs2Design⟩

def qr11 : Nat → Bool := fun x =>
  Nat.beq x 1 || Nat.beq x 3 || Nat.beq x 4 || Nat.beq x 5 || Nat.beq x 9

theorem qr11_design : Is2Design (cyc 11 qr11) 11 11 5 2 := diffset_design (diffsetB_spec rfl)

theorem hadamard_twelve : IsHadamard (border (cyc 11 qr11)) 12 :=
  (hadamard_of_design (m := 2) (symmetric_bibd qr11_design (by decide))).1

theorem three_design_twelve :
    IsTDesign (threeA (border (cyc 11 qr11)) 11) 12 22 3 6 2 :=
  three_design_of_hadamard (m := 2) hadamard_twelve
    (hadamard_of_design (m := 2) (symmetric_bibd qr11_design (by decide))).2.1

theorem hadamard_family (a : Nat) : ∀ c, ∃ H, IsHadamard H (12^c * 2^a)
  | 0 => ⟨sylv a, by rw [Nat.pow_zero, Nat.one_mul]; exact sylvester a⟩
  | c+1 => by
    obtain ⟨H, hH⟩ := hadamard_family a c
    refine ⟨kron (border (cyc 11 qr11)) H (12^c * 2^a), ?_⟩
    have e : 12^(c+1) * 2^a = 12^c * 2^a * 12 := by
      show 12^c * 12 * 2^a = _
      rw [nmul_assoc, Nat.mul_comm 12, ← nmul_assoc]
    rw [e]
    exact hadamard_kron hadamard_twelve hH

theorem hadamard_iff_design {m : Nat} (hm : 1 ≤ m) :
    (∃ H, IsHadamard H (4*m)) ↔ ∃ A, Is2Design A (4*m-1) (4*m-1) (2*m-1) (m-1) := by
  obtain ⟨n, hn⟩ : ∃ n, m = n+1 := by
    obtain ⟨n, hn⟩ := Nat.le.dest hm
    exact ⟨n, by rw [← hn, Nat.add_comm]⟩
  rw [hn]
  constructor
  · intro ⟨H, h⟩
    obtain ⟨h', hN⟩ := hadamard_normalize h
    exact ⟨_, (design_of_hadamard (m := n) h' hN).toIs2Design⟩
  · intro ⟨A, h⟩
    cases n with
    | zero => exact ⟨sylv 2, sylvester_4⟩
    | succ n =>
      have h' : Is2Design A (4*(n+1)+3) (4*(n+1)+3) (2*(n+1)+1) (n+1) := h
      exact ⟨border A, (hadamard_of_design (symmetric_bibd h'
        (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))))).1⟩

theorem hadamard_iff_three_design {m : Nat} (hm : 1 ≤ m) :
    (∃ H, IsHadamard H (4*m)) ↔ ∃ A b, IsTDesign A (4*m) b 3 (2*m) (m-1) := by
  obtain ⟨n, hn⟩ : ∃ n, m = n+1 := by
    obtain ⟨n, hn⟩ := Nat.le.dest hm
    exact ⟨n, by rw [← hn, Nat.add_comm]⟩
  rw [hn]
  constructor
  · intro ⟨H, h⟩
    obtain ⟨h', hN⟩ := hadamard_normalize h
    exact ⟨_, _, three_design_of_hadamard (m := n) h' hN.1⟩
  · intro ⟨A, b, h⟩
    cases n with
    | zero => exact ⟨sylv 2, sylvester_4⟩
    | succ n =>
      have h' : IsTDesign A (4*(n+1)+4) b 3 (2*(n+1)+2) (n+1) := h
      exact (hadamard_iff_design (m := n+1+1) (Nat.succ_le_succ (Nat.zero_le _))).2
        ⟨_, design_of_three_design (Nat.succ_pos n) h'⟩

theorem hadamard_iff_three_design_blocks {m : Nat} (hm : 1 ≤ m) :
    (∃ H, IsHadamard H (4*m)) ↔ ∃ A, IsTDesign A (4*m) (8*m-2) 3 (2*m) (m-1) := by
  constructor
  · intro ⟨H, h⟩
    obtain ⟨n, hn⟩ : ∃ n, m = n+1 := by
      obtain ⟨n, hn⟩ := Nat.le.dest hm
      exact ⟨n, by rw [← hn, Nat.add_comm]⟩
    rw [hn] at h ⊢
    obtain ⟨h', hN⟩ := hadamard_normalize h
    have e : 8*(n+1)-2 = 4*n+3 + (4*n+3) := by
      show 8*n+6 = _
      exact zcast_inj (ring1 (n:Int) (fun n => 8*n+6) (fun n => 4*n+3 + (4*n+3)) rfl)
    rw [e]
    exact ⟨_, three_design_of_hadamard (m := n) h' hN.1⟩
  · intro ⟨A, h⟩
    exact (hadamard_iff_three_design hm).2 ⟨A, _, h⟩

theorem design_iff_three_design {m : Nat} (hm : 1 ≤ m) :
    (∃ A, Is2Design A (4*m-1) (4*m-1) (2*m-1) (m-1)) ↔
      ∃ A b, IsTDesign A (4*m) b 3 (2*m) (m-1) :=
  (hadamard_iff_design hm).symm.trans (hadamard_iff_three_design hm)

end DesignKit
