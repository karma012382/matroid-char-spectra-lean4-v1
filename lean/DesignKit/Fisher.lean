import DesignKit.BIBD
set_option genInjectivity false
set_option genCtorIdx false
namespace DesignKit

noncomputable def Z (A : Nat → Nat → Bool) : Nat → Nat → Int := fun p j => ind (A p j)

noncomputable def gramM (r lam : Int) : Nat → Nat → Int := fun p q => (r - lam) * dl p q + lam

noncomputable def gramInv (r k lam : Int) : Nat → Nat → Int := fun p q => r * k * dl p q - lam

theorem mm_joint (A : Nat → Nat → Bool) (b p q : Nat) :
    mm b (Z A) (Z (tr A)) p q = (joint A b p q : Int) := (joint_S A b p q).symm

theorem gram_identity {A : Nat → Nat → Bool} {v b r k lam : Nat} (h : IsBIBD A v b r k lam)
    {p q : Nat} (hp : p < v) (hq : q < v) :
    mm b (Z A) (Z (tr A)) p q = gramM r lam p q := by
  rw [mm_joint, joint_gram h.toIs2Design hp hq, h.deg_eq p hp, zmul_comm]; rfl

theorem gram_inverse {v : Nat} {r k lam : Int} (hr : r * k = r + lam * ((v : Int) - 1))
    {p q : Nat} (hp : p < v) (hq : q < v) :
    mm v (gramM r lam) (gramInv r k lam) p q = (r - lam) * (r * k) * dl p q := by
  have e : mm v (gramM r lam) (gramInv r k lam) p q
      = S v (fun i => dl p i * ((r - lam) * gramInv r k lam i q))
        + lam * S v (fun i => gramInv r k lam i q) := by
    rw [← S_mul, ← S_add]
    exact S_congr (fun i _ => ring4 (dl p i) (r - lam) lam (gramInv r k lam i q)
      (fun d a l g => (a * d + l) * g) (fun d a l g => d * (a * g) + l * g) rfl)
  have e2 : S v (fun i => gramInv r k lam i q) = r * k - v * lam := by
    show S v (fun i => r * k * dl i q - lam) = _
    rw [S_sub, S_const, S_dl_right hq (fun _ => r * k)]
  rw [e, S_dl hp (fun i => (r - lam) * gramInv r k lam i q), e2]
  exact lc1 hr lam (ring5 r k lam (v : Int) (dl p q)
    (fun r k l v d => (r - l) * (r * k * d - l) + l * (r * k - v * l) - (r - l) * (r * k) * d)
    (fun r k l v _ => l * (r * k - (r + l * (v - 1)))) rfl)

theorem rows_independent {A : Nat → Nat → Bool} {v b r k lam : Nat} (h : IsBIBD A v b r k lam)
    (hne : (r : Int) - lam ≠ 0) (hrk : (r : Int) * k ≠ 0) : RowsIndep (Z A) v b := by
  by_cases hv : 0 < v
  · refine rowsIndep_of_right_inv (N := mm v (Z (tr A)) (gramInv r k lam))
      (zmul_ne_zero hne hrk) (fun i j hi hj => ?_)
    rw [← mm_assoc, mm_congr_left (fun q hq => gram_identity h hi hq)]
    refine gram_inverse ?_ hi hj
    have := point_identityZ h.toIs2Design hv
    rw [h.deg_eq 0 hv] at this; exact this
  · intro x _ i hi
    exact absurd (Nat.lt_of_le_of_lt (Nat.zero_le i) hi) hv

theorem lam_lt_deg {A : Nat → Nat → Bool} {v b k lam : Nat} (h : Is2Design A v b k lam)
    (hkv : k < v) (hl : 0 < lam) {p : Nat} (hp : p < v) (hk : 1 ≤ k) : lam < deg A b p := by
  apply Nat.lt_of_not_le
  intro hle
  have h1 := point_identity h hp
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, (Nat.sub_one_add_one_eq_of_pos hk).symm⟩
  rw [Nat.mul_succ, Nat.add_comm] at h1
  have h2 : deg A b p * k' = lam * (v - 1) := nadd_left_cancel h1
  have h3 : lam * k' < lam * (v - 1) :=
    Nat.mul_lt_mul_of_pos_left (Nat.lt_of_succ_le (Nat.le_sub_one_of_lt hkv)) hl
  exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right k' hle) (h2 ▸ h3))

theorem two_le_of_nontrivial {A : Nat → Nat → Bool} {v b k lam : Nat} (h : Is2Design A v b k lam)
    (hk : 1 ≤ k) (hkv : k < v) (hl : 0 < lam) : 2 ≤ k := by
  cases Nat.lt_or_eq_of_le hk with
  | inl h1 => exact h1
  | inr h1 =>
    subst h1
    have h0 := point_identity h (Nat.lt_trans (Nat.succ_pos 0) hkv)
    rw [Nat.mul_one] at h0
    have h2 : lam * (v - 1) = 0 := (nadd_left_cancel (a := deg A b 0) (h0 : _ + 0 = _)).symm
    have h3 : 0 < lam * (v - 1) := Nat.mul_pos hl (Nat.le_sub_one_of_lt hkv)
    rw [h2] at h3; exact absurd h3 (Nat.lt_irrefl 0)

theorem design_rows_independent {A : Nat → Nat → Bool} {v b k lam : Nat}
    (h : Is2Design A v b k lam) (hk : 1 ≤ k) (hkv : k < v) (hl : 0 < lam) :
    RowsIndep (Z A) v b := by
  have hv : 0 < v := Nat.lt_of_le_of_lt (Nat.zero_le k) hkv
  have hB := h.toBIBD (two_le_of_nontrivial h hk hkv hl) hv
  have hr := lam_lt_deg h hkv hl hv hk
  refine rows_independent hB ?_ ?_
  · rw [← zcast_sub (Nat.le_of_lt hr)]
    apply zcast_ne_zero
    apply Nat.lt_of_add_lt_add_right (n := lam)
    rw [nsub_add_cancel (Nat.le_of_lt hr), Nat.zero_add]; exact hr
  · exact zmul_ne_zero (zcast_ne_zero (Nat.lt_of_le_of_lt (Nat.zero_le _) hr)) (zcast_ne_zero hk)

theorem fisher {A : Nat → Nat → Bool} {v b k lam : Nat} (h : Is2Design A v b k lam)
    (hk : 1 ≤ k) (hkv : k < v) (hl : 0 < lam) : v ≤ b :=
  rank_le (design_rows_independent h hk hkv hl)

theorem lam_pos_of_block {A : Nat → Nat → Bool} {v b k lam : Nat} (h : Is2Design A v b k lam)
    (hk : 2 ≤ k) (hb : 0 < b) : 0 < lam := by
  apply Nat.pos_of_ne_zero
  intro e
  have hv : 0 < v := by
    cases Nat.eq_zero_or_pos v with
    | inr h => exact h
    | inl h0 =>
      have h1 := h.size_eq 0 hb
      rw [h0] at h1
      have h2 : 0 = k := h1
      rw [← h2] at hk; exact absurd hk (Nat.not_lt_zero 1)
  have h1 := pair_count_total (h.toBIBD hk hv)
  rw [e, Nat.zero_mul] at h1
  have h2 : 0 < b * (k * (k - 1)) :=
    Nat.mul_pos hb (Nat.mul_pos (Nat.lt_of_lt_of_le (Nat.succ_pos 1) hk) (Nat.le_sub_one_of_lt hk))
  rw [h1] at h2; exact Nat.lt_irrefl 0 h2

theorem fisher_of_block {A : Nat → Nat → Bool} {v b k lam : Nat} (h : Is2Design A v b k lam)
    (hk : 2 ≤ k) (hkv : k < v) (hb : 0 < b) : v ≤ b :=
  fisher h (Nat.le_of_succ_le hk) hkv (lam_pos_of_block h hk hb)

theorem fisher_k_le_r {A : Nat → Nat → Bool} {v b r k lam : Nat} (h : IsBIBD A v b r k lam)
    (hk : 1 ≤ k) (hkv : k < v) (hl : 0 < lam) : k ≤ r := by
  have hb := fisher h.toIs2Design hk hkv hl
  have h1 : v * k ≤ v * r := by rw [← bk_eq_vr h]; exact Nat.mul_le_mul_right k hb
  exact Nat.le_of_mul_le_mul_left h1 (Nat.lt_of_le_of_lt (Nat.zero_le k) hkv)

theorem fisher_nonuniform {A : Nat → Nat → Bool} {v b lam : Nat}
    (hj : ∀ p q, p < v → q < v → p ≠ q → joint A b p q = lam)
    (hd : ∀ p, p < v → lam < deg A b p) : v ≤ b := by
  apply rank_le (M := Z A)
  intro x hx

  have h1 : ∀ p, p < v →
      ((deg A b p - lam : Nat) : Int) * x p + (lam : Int) * S v x = 0 := by
    intro p hp
    have e0 : S b (fun j => S v (fun i => x i * Z A i j) * Z (tr A) j p) = 0 :=
      S_eq_zero (fun j hj => by rw [hx j hj, zzero_mul])
    have e1 : S b (fun j => S v (fun i => x i * Z A i j) * Z (tr A) j p)
        = S v (fun i => x i * mm b (Z A) (Z (tr A)) i p) :=
      mm_assoc v b (fun _ i => x i) (Z A) (Z (tr A)) 0 p
    have e2 : S v (fun i => x i * mm b (Z A) (Z (tr A)) i p)
        = S v (fun i => dl p i * (((deg A b p - lam : Nat) : Int) * x i) + (lam : Int) * x i) := by
      apply S_congr
      intro i hi
      rw [mm_joint]
      by_cases e : p = i
      · subst e
        rw [joint_self, dl_self, zcast_sub (Nat.le_of_lt (hd p hp))]
        exact ring3 (x p) (deg A b p : Int) (lam : Int) (fun x d _ => x * d)
          (fun x d l => 1 * ((d - l) * x) + l * x) rfl
      · rw [hj i p hi hp (fun e' => e e'.symm), dl_ne e, zzero_mul, zzero_add, zmul_comm]
    rw [e1, e2, S_add, S_mul, S_dl hp (fun i => ((deg A b p - lam : Nat) : Int) * x i)] at e0
    exact e0

  apply S_pos_def (w := fun p => deg A b p - lam) (l := lam) (X := S v x)
  · intro p hp
    apply Nat.lt_of_add_lt_add_right (n := lam)
    rw [nsub_add_cancel (Nat.le_of_lt (hd p hp)), Nat.zero_add]; exact hd p hp
  · have e : S v (fun p => x p * (((deg A b p - lam : Nat) : Int) * x p + (lam : Int) * S v x)) = 0 :=
      S_eq_zero (fun p hp => by rw [h1 p hp, zmul_zero])
    have e1 : S v (fun p => x p * (((deg A b p - lam : Nat) : Int) * x p + (lam : Int) * S v x))
        = S v (fun p => ((deg A b p - lam : Nat) : Int) * (x p * x p) + x p * ((lam : Int) * S v x)) :=
      S_congr (fun p _ => ring4 (x p) ((deg A b p - lam : Nat) : Int) (lam : Int) (S v x)
        (fun x d l s => x * (d * x + l * s)) (fun x d l s => d * (x * x) + x * (l * s)) rfl)
    rw [e1, S_add, S_mul_right] at e
    rw [← e]
    exact congrArg (S v (fun p => ((deg A b p - lam : Nat) : Int) * (x p * x p)) + ·)
      (ring2 (lam : Int) (S v x) (fun l s => l * (s * s)) (fun l s => s * (l * s)) rfl)

theorem deBruijn_erdos {A : Nat → Nat → Bool} {v b : Nat} (hv : 2 ≤ v)
    (hj : ∀ p q, p < v → q < v → p ≠ q → joint A b p q = 1)
    (hs : ∀ j, j < b → size A v j < v) : v ≤ b := by
  apply fisher_nonuniform hj
  intro p hp

  obtain ⟨q, hq, _, hqp⟩ := exists_avoid1 (n := v) (f := fun _ => true)
    (by rw [cnt_all (fun _ _ => rfl)]; exact hv) p
  obtain ⟨j, hjb, hjA⟩ := exists_of_cnt_pos
    (show 0 < joint A b p q by rw [hj p q hp hq (fun e => hqp e.symm)]; exact Nat.succ_pos 0)
  have hx : 0 < cnt v (fun x => !(A x j)) := by
    apply Nat.pos_of_ne_zero
    intro e
    have h1 := cnt_not v (fun x => A x j)
    rw [e, Nat.zero_add] at h1
    exact Nat.ne_of_lt (hs j hjb) h1
  obtain ⟨x, hxv, hxj⟩ := exists_of_cnt_pos hx
  have hpx : p ≠ x := by
    intro e
    rw [← e] at hxj
    have hxj' : (!(A p j)) = true := hxj
    rw [band_left hjA] at hxj'; exact nomatch hxj'
  obtain ⟨j', hjb', hjA'⟩ := exists_of_cnt_pos
    (show 0 < joint A b p x by rw [hj p x hp hxv hpx]; exact Nat.succ_pos 0)
  have hjj : j' ≠ j := by
    intro e
    rw [e] at hjA'
    have hxj' : (!(A x j)) = true := hxj
    rw [band_right hjA'] at hxj'; exact nomatch hxj'

  apply Nat.lt_of_not_le
  intro hle
  have h1 : deg A b p = 1 := Nat.le_antisymm hle (cnt_pos hjb (band_left hjA))
  obtain ⟨i, _, _, huniq⟩ := cnt_eq_one_iff.1 h1
  exact hjj ((huniq j' hjb' (band_left hjA')).trans (huniq j hjb (band_left hjA)).symm)

end DesignKit
