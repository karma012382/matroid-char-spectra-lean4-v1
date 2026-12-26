import DesignKit.Fisher
set_option genInjectivity false
set_option genCtorIdx false
namespace DesignKit

theorem meet_moment1 {A : Nat → Nat → Bool} {v b r k lam : Nat} (h : IsBIBD A v b r k lam)
    {j : Nat} (hj : j < b) : S b (fun i => (meet A v j i : Int)) = (r : Int) * k := by
  have h1 : S b (fun i => (meet A v j i : Int)) = S v (fun p => ind (A p j) * (deg A b p : Int)) :=
    joint_sum (tr A) b v j
  rw [h1, S_congr (fun p hp => by rw [h.deg_eq p hp]), S_mul_right, ← size_S, h.size_eq j hj,
    zmul_comm]

theorem meet_moment2 {A : Nat → Nat → Bool} {v b r k lam : Nat} (h : IsBIBD A v b r k lam)
    {j l : Nat} (hj : j < b) (hl : l < b) :
    S b (fun i => (meet A v j i : Int) * (meet A v i l : Int))
      = ((r : Int) - lam) * (meet A v j l : Int) + lam * ((k : Int) * k) := by

  have e1 : S b (fun i => (meet A v j i : Int) * (meet A v i l : Int))
      = mm b (mm v (Z (tr A)) (Z A)) (mm v (Z (tr A)) (Z A)) j l :=
    S_congr (fun i _ => by
      show _ = mm v (Z (tr A)) (Z A) j i * mm v (Z (tr A)) (Z A) i l
      rw [meet_S, meet_S]; rfl)
  have e2 : ∀ p, p < v → mm b (Z A) (mm v (Z (tr A)) (Z A)) p l
      = ((r : Int) - lam) * Z A p l + lam * k := by
    intro p hp
    rw [← mm_assoc, mm_congr_left (fun q hq => gram_identity h hp hq)]
    have : mm v (gramM r lam) (Z A) p l
        = S v (fun q => dl p q * (((r : Int) - lam) * Z A q l)) + (lam : Int) * S v (fun q => Z A q l) := by
      rw [← S_mul, ← S_add]
      exact S_congr (fun q _ => ring4 (dl p q) ((r : Int) - lam) (lam : Int) (Z A q l)
        (fun d a l g => (a * d + l) * g) (fun d a l g => d * (a * g) + l * g) rfl)
    rw [this, S_dl hp (fun q => ((r : Int) - lam) * Z A q l),
      show S v (fun q => Z A q l) = (k : Int) from by rw [← h.size_eq l hl, size_S]; rfl]
  have e3 : mm v (Z (tr A)) (mm b (Z A) (mm v (Z (tr A)) (Z A))) j l
      = S v (fun p => ((r : Int) - lam) * (ind (A p j) * ind (A p l)) + ind (A p j) * (lam * k)) := by
    apply S_congr
    intro p hp
    rw [e2 p hp]
    exact ring4 (ind (A p j)) ((r : Int) - lam) (ind (A p l)) ((lam : Int) * k)
      (fun a c g x => a * (c * g + x)) (fun a c g x => c * (a * g) + a * x) rfl
  rw [e1, mm_assoc, e3, S_add, S_mul, S_mul_right, ← meet_S, ← size_S, h.size_eq j hj]
  exact ring4 ((r : Int) - lam) (meet A v j l : Int) (lam : Int) (k : Int)
    (fun c m l k => c * m + k * (l * k)) (fun c m l k => c * m + l * (k * k)) rfl

theorem symmetric_deg {A : Nat → Nat → Bool} {v k lam : Nat} (h : Is2Design A v v k lam)
    (hk : 2 ≤ k) {p : Nat} (hp : p < v) : deg A v p = k := by
  have hv : 0 < v := Nat.lt_of_le_of_lt (Nat.zero_le p) hp
  have hB := h.toBIBD hk hv
  rw [hB.deg_eq p hp]
  exact Nat.le_antisymm
    (Nat.le_of_mul_le_mul_left (Nat.le_of_eq (bk_eq_vr hB).symm) hv)
    (Nat.le_of_mul_le_mul_left (Nat.le_of_eq (bk_eq_vr hB)) hv)

theorem ryser_gram {A : Nat → Nat → Bool} {v k lam : Nat} (h : Is2Design A v v k lam)
    (hk : 2 ≤ k) {i j : Nat} (hi : i < v) (hj : j < v) :
    (meet A v i j : Int) = dl i j * ((k : Int) - lam) + lam := by
  have hv : 0 < v := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
  have hB : IsBIBD A v v k k lam := { h with deg_eq := fun _ hp => symmetric_deg h hk hp }
  have hlam := point_identityZ h hv
  rw [symmetric_deg h hk hv] at hlam
  have m1 := meet_moment1 hB hi
  have m2 := meet_moment2 hB hi hi
  have hself : (meet A v i i : Int) = k := by rw [meet_self, h.size_eq i hi]
  rw [hself] at m2

  have hsum : S v (fun l => ((meet A v i l : Int) - (dl i l * ((k : Int) - lam) + lam))
      * ((meet A v i l : Int) - (dl i l * ((k : Int) - lam) + lam))) = 0 := by
    have hpt : ∀ l, l < v → ((meet A v i l : Int) - (dl i l * ((k : Int) - lam) + lam))
        * ((meet A v i l : Int) - (dl i l * ((k : Int) - lam) + lam))
        = (meet A v i l : Int) * (meet A v l i : Int) + (-2 * lam) * (meet A v i l : Int)
          + (lam : Int) * lam + dl i l * -(((k : Int) - lam) * ((k : Int) - lam)) := by
      intro l _
      rw [meet_comm A v l i]
      by_cases e : i = l
      · subst e
        rw [dl_self, hself]
        exact ring2 (k : Int) (lam : Int)
          (fun k l => (k - (1 * (k - l) + l)) * (k - (1 * (k - l) + l)))
          (fun k l => k * k + -2 * l * k + l * l + 1 * -((k - l) * (k - l))) rfl
      · rw [dl_ne e]
        exact ring3 (meet A v i l : Int) (k : Int) (lam : Int)
          (fun m k l => (m - (0 * (k - l) + l)) * (m - (0 * (k - l) + l)))
          (fun m k l => m * m + -2 * l * m + l * l + 0 * -((k - l) * (k - l))) rfl
    rw [S_congr hpt, S_add, S_add, S_add, S_mul, m1, m2, S_const,
      S_dl hi (fun _ => -(((k : Int) - lam) * ((k : Int) - lam)))]
    exact lc1 hlam (-(lam : Int)) (ring3 (k : Int) (lam : Int) (v : Int)
      (fun k l v => (k - l) * k + l * (k * k) + -2 * l * (k * k) + v * (l * l)
        + -((k - l) * (k - l)) - 0)
      (fun k l v => -l * (k * k - (k + l * (v - 1)))) rfl)
  exact zeq_of_sub (S_sq_zero hsum j hj)

theorem ryser {A : Nat → Nat → Bool} {v k lam : Nat} (h : Is2Design A v v k lam) (hk : 2 ≤ k)
    {i j : Nat} (hi : i < v) (hj : j < v) (hij : i ≠ j) : meet A v i j = lam := by
  apply zcast_inj
  rw [ryser_gram h hk hi hj, dl_ne hij, zzero_mul, zzero_add]

theorem dual_design {A : Nat → Nat → Bool} {v k lam : Nat} (h : Is2Design A v v k lam)
    (hk : 2 ≤ k) : Is2Design (tr A) v v k lam where
  size_eq _ hp := symmetric_deg h hk hp
  joint_eq _ _ hi hj hij := ryser h hk hi hj hij

theorem dual_design_iff {A : Nat → Nat → Bool} {v k lam : Nat} (hk : 2 ≤ k) :
    Is2Design A v v k lam ↔ Is2Design (tr A) v v k lam :=
  ⟨fun h => dual_design h hk, fun h => dual_design h hk⟩

theorem symmetric_normal {A : Nat → Nat → Bool} {v k lam : Nat} (h : Is2Design A v v k lam)
    (hk : 2 ≤ k) {i j : Nat} (hi : i < v) (hj : j < v) :
    mm v (Z (tr A)) (Z A) i j = mm v (Z A) (Z (tr A)) i j := by
  have h1 : mm v (Z (tr A)) (Z A) i j = (meet A v i j : Int) := (meet_S A v i j).symm
  rw [h1, mm_joint, ryser_gram h hk hi hj, joint_gram h hi hj, symmetric_deg h hk hi]

theorem ryser_by_inverse {A : Nat → Nat → Bool} {v k lam : Nat} (h : Is2Design A v v k lam)
    (hk : 1 ≤ k) (hkv : k < v) (hl : 0 < lam) {i j : Nat} (hi : i < v) (hj : j < v) :
    (meet A v i j : Int) = dl i j * ((k : Int) - lam) + lam := by
  have hk2 := two_le_of_nontrivial h hk hkv hl
  have hv : 0 < v := Nat.lt_of_le_of_lt (Nat.zero_le k) hkv
  have hB : IsBIBD A v v k k lam := { h with deg_eq := fun _ hp => symmetric_deg h hk2 hp }
  have hlk : lam < k := by
    have := lam_lt_deg h hkv hl hv hk; rw [symmetric_deg h hk2 hv] at this; exact this
  have hk0 : (k : Int) ≠ 0 := zcast_ne_zero hk
  have hkl : (k : Int) - lam ≠ 0 := by
    intro e; exact Nat.ne_of_gt hlk (zcast_inj (zeq_of_sub e))
  have hlam := point_identityZ h hv
  rw [symmetric_deg h hk2 hv] at hlam
  have right : ∀ p q, p < v → q < v →
      mm v (Z A) (mm v (Z (tr A)) (gramInv k k lam)) p q
        = ((k : Int) - lam) * ((k : Int) * k) * dl p q := by
    intro p q hp hq
    rw [← mm_assoc, mm_congr_left (fun q hq => gram_identity hB hp hq)]
    exact gram_inverse hlam hp hq
  have left := left_inv_of_right_inv (zmul_ne_zero hkl (zmul_ne_zero hk0 hk0)) right i j hi hj

  have hsz : ∀ l, l < v → S v (fun p => ind (A p l)) = (k : Int) := by
    intro l hl; rw [← size_S, h.size_eq l hl]
  have e1 : ∀ p, p < v → mm v (Z (tr A)) (gramInv k k lam) i p
      = (k : Int) * k * ind (A p i) - lam * k := by
    intro p hp
    have : mm v (Z (tr A)) (gramInv k k lam) i p
        = S v (fun q => ((k : Int) * k * ind (A q i)) * dl q p) - S v (fun q => (lam : Int) * ind (A q i)) := by
      rw [← S_sub]
      exact S_congr (fun q _ => ring4 (ind (A q i)) ((k : Int) * k) (dl q p) (lam : Int)
        (fun a c d l => a * (c * d - l)) (fun a c d l => c * a * d - l * a) rfl)
    rw [this, S_dl_right hp (fun q => (k : Int) * k * ind (A q i)), S_mul, hsz i hi]
  have e2 : mm v (mm v (Z (tr A)) (gramInv k k lam)) (Z A) i j
      = (k : Int) * k * (meet A v i j : Int) - lam * k * k := by
    have : mm v (mm v (Z (tr A)) (gramInv k k lam)) (Z A) i j
        = S v (fun p => ((k : Int) * k * ind (A p i) - lam * k) * ind (A p j)) :=
      S_congr (fun p hp => by rw [e1 p hp]; rfl)
    have hk' : (lam : Int) * k * k = S v (fun p => lam * k * ind (A p j)) := by
      rw [S_mul, hsz j hj]
    rw [this, meet_S, ← S_mul, hk', ← S_sub]
    exact S_congr (fun p _ => ring4 (k : Int) (ind (A p i)) (lam : Int) (ind (A p j))
      (fun k a l g => (k * k * a - l * k) * g) (fun k a l g => k * k * (a * g) - l * k * g) rfl)
  rw [e2] at left
  apply zmul_left_cancel (zmul_ne_zero hk0 hk0)
  exact lc1 left 1 (ring4 (k : Int) (lam : Int) (meet A v i j : Int) (dl i j)
    (fun k l m d => k * k * m - k * k * (d * (k - l) + l))
    (fun k l m d => 1 * (k * k * m - l * k * k - (k - l) * (k * k) * d)) rfl)

theorem symmetric_lam_lt {A : Nat → Nat → Bool} {v k lam : Nat} (h : Is2Design A v v k lam)
    (hk : 1 ≤ k) (hkv : k < v) (hl : 0 < lam) : lam < k := by
  have hv : 0 < v := Nat.lt_of_le_of_lt (Nat.zero_le k) hkv
  have := lam_lt_deg h hkv hl hv hk
  rw [symmetric_deg h (two_le_of_nontrivial h hk hkv hl) hv] at this; exact this

theorem symmetric_blocks_distinct {A : Nat → Nat → Bool} {v k lam : Nat}
    (h : Is2Design A v v k lam) (hk : 1 ≤ k) (hkv : k < v) (hl : 0 < lam)
    {i j : Nat} (hi : i < v) (hj : j < v) (hij : i ≠ j) :
    ¬ ∀ p, p < v → A p i = A p j := by
  intro e
  have h1 := ryser h (two_le_of_nontrivial h hk hkv hl) hi hj hij
  have h2 : meet A v i j = k := by
    rw [← h.size_eq i hi, ← meet_self]
    exact cnt_congr (fun p hp => by rw [e p hp])
  have h3 := symmetric_lam_lt h hk hkv hl
  rw [← h1, h2] at h3; exact Nat.lt_irrefl k h3

theorem subset_of_cnt_eq {n : Nat} {f g : Nat → Bool} (h : cnt n f ≤ cnt n (fun i => f i && g i))
    {i : Nat} (hi : i < n) (hf : f i = true) : g i = true := by
  cases hg : g i with
  | true => rfl
  | false =>
    exfalso
    have h1 : cnt n (fun i => f i && g i) + cnt n (fun i => f i && !(g i)) = cnt n f := by
      apply zcast_inj
      rw [Int.natCast_add, cnt_S, cnt_S, cnt_S, ← S_add]
      exact S_congr (fun i _ => by cases f i <;> cases g i <;> rfl)
    have h2 : 0 < cnt n (fun i => f i && !(g i)) :=
      cnt_pos hi (by show (f i && !(g i)) = true; rw [hf, hg]; rfl)
    rw [← h1] at h
    exact Nat.not_lt_of_le h (Nat.lt_add_of_pos_right h2)

theorem symmetric_of_constant_meet {A : Nat → Nat → Bool} {v b k lam mu : Nat}
    (h : Is2Design A v b k lam) (hk : 1 ≤ k) (hkv : k < v) (hl : 0 < lam)
    (hmu : ∀ i j, i < b → j < b → i ≠ j → meet A v i j = mu) : b = v := by
  have hv : 0 < v := Nat.lt_of_le_of_lt (Nat.zero_le k) hkv
  have hB := h.toBIBD (two_le_of_nontrivial h hk hkv hl) hv
  have hF := fisher h hk hkv hl
  have hb : 2 ≤ b := Nat.le_trans (Nat.lt_of_le_of_lt hk hkv) hF
  refine Nat.le_antisymm (fisher_nonuniform (A := tr A) (lam := mu) hmu (fun j hj => ?_)) hF

  show mu < size A v j
  apply Nat.lt_of_not_le
  intro hle
  obtain ⟨p, hp, hpj⟩ := exists_of_cnt_pos (show 0 < size A v j by rw [h.size_eq j hj]; exact hk)
  have hall : ∀ i, i < b → A p i = true := by
    intro i hi
    by_cases e : j = i
    · rw [← e]; exact hpj
    · refine subset_of_cnt_eq (f := fun q => A q j) (g := fun q => A q i) ?_ hp hpj
      show size A v j ≤ meet A v j i
      rw [hmu j i hj hi e]; exact hle
  have hdeg : deg A b p = b := cnt_all hall
  have h1 := bk_eq_vr hB
  rw [← hB.deg_eq p hp, hdeg, Nat.mul_comm v b] at h1
  have hb0 : 0 < b := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hb
  exact Nat.not_lt_of_le (Nat.le_of_mul_le_mul_left (Nat.le_of_eq h1.symm) hb0) hkv

theorem symmetric_iff_constant_meet {A : Nat → Nat → Bool} {v b k lam : Nat}
    (h : Is2Design A v b k lam) (hk : 1 ≤ k) (hkv : k < v) (hl : 0 < lam) :
    b = v ↔ ∃ mu, ∀ i j, i < b → j < b → i ≠ j → meet A v i j = mu := by
  constructor
  · intro e; subst e
    exact ⟨lam, fun i j hi hj hij => ryser h (two_le_of_nontrivial h hk hkv hl) hi hj hij⟩
  · intro ⟨mu, hmu⟩; exact symmetric_of_constant_meet h hk hkv hl hmu

noncomputable def derived (A : Nat → Nat → Bool) (v j0 : Nat) : Nat → Nat → Bool :=
  fun i j => A (enum v (fun p => A p j0) i) (skip j0 j)

noncomputable def residual (A : Nat → Nat → Bool) (v j0 : Nat) : Nat → Nat → Bool :=
  fun i j => A (enum v (fun p => !(A p j0)) i) (skip j0 j)

theorem derived_design {A : Nat → Nat → Bool} {v k lam j0 : Nat} (h : Is2Design A v v k lam)
    (hk : 2 ≤ k) (hj0 : j0 < v) : Is2Design (derived A v j0) k (v - 1) lam (lam - 1) := by
  cases v with
  | zero => exact absurd hj0 (Nat.not_lt_zero _)
  | succ n =>
    have hsz : cnt (n+1) (fun p => A p j0) = k := h.size_eq j0 hj0
    constructor
    · intro j hj
      show cnt k (fun i => A (enum (n+1) (fun p => A p j0) i) (skip j0 j)) = lam
      rw [← hsz, cnt_enum (n+1) (fun p => A p j0) (fun p => A p (skip j0 j))]
      exact ryser h hk hj0 (skip_lt hj) (fun e => skip_ne j0 j e.symm)
    · intro i i' hi hi' hne
      rw [← hsz] at hi hi'
      have hp := enum_spec hi
      have hq := enum_spec hi'
      have hpq := h.joint_eq _ _ hp.1 hq.1 (fun e => hne (enum_inj hi hi' e))
      have h1 := cnt_skip hj0 (fun j => A (enum (n+1) (fun p => A p j0) i) j
        && A (enum (n+1) (fun p => A p j0) i') j)
      have h2 : (A (enum (n+1) (fun p => A p j0) i) j0
        && A (enum (n+1) (fun p => A p j0) i') j0) = true := band_intro hp.2 hq.2
      rw [h2] at h1
      exact (nsub_eq_of_eq_add (hpq.symm.trans h1)).symm

theorem residual_design {A : Nat → Nat → Bool} {v k lam j0 : Nat} (h : Is2Design A v v k lam)
    (hk : 2 ≤ k) (hj0 : j0 < v) :
    Is2Design (residual A v j0) (v - k) (v - 1) (k - lam) lam := by
  cases v with
  | zero => exact absurd hj0 (Nat.not_lt_zero _)
  | succ n =>
    have hsz : cnt (n+1) (fun p => !(A p j0)) = n+1 - k := by
      have h1 := cnt_not (n+1) (fun p => A p j0)
      rw [show cnt (n+1) (fun p => A p j0) = k from h.size_eq j0 hj0] at h1
      exact (nsub_eq_of_eq_add h1.symm).symm
    constructor
    · intro j hj
      show cnt (n+1-k) (fun i => A (enum (n+1) (fun p => !(A p j0)) i) (skip j0 j)) = k - lam
      rw [← hsz, cnt_enum (n+1) (fun p => !(A p j0)) (fun p => A p (skip j0 j))]
      have h1 : cnt (n+1) (fun p => !(A p j0) && A p (skip j0 j)) + meet A (n+1) j0 (skip j0 j)
          = size A (n+1) (skip j0 j) := by
        apply zcast_inj
        rw [Int.natCast_add, cnt_S, meet_S, size_S, ← S_add]
        exact S_congr (fun p _ => by cases A p j0 <;> cases A p (skip j0 j) <;> rfl)
      rw [ryser h hk hj0 (skip_lt hj) (fun e => skip_ne j0 j e.symm), h.size_eq _ (skip_lt hj)] at h1
      exact (nsub_eq_of_eq_add h1.symm).symm
    · intro i i' hi hi' hne
      rw [← hsz] at hi hi'
      have hp := enum_spec hi
      have hq := enum_spec hi'
      have hpq := h.joint_eq _ _ hp.1 hq.1 (fun e => hne (enum_inj hi hi' e))
      have h1 := cnt_skip hj0 (fun j => A (enum (n+1) (fun p => !(A p j0)) i) j
        && A (enum (n+1) (fun p => !(A p j0)) i') j)
      have h2 : (A (enum (n+1) (fun p => !(A p j0)) i) j0
          && A (enum (n+1) (fun p => !(A p j0)) i') j0) = false := by
        have hp2 : (!(A (enum (n+1) (fun p => !(A p j0)) i) j0)) = true := hp.2
        cases hb : A (enum (n+1) (fun p => !(A p j0)) i) j0 with
        | false => rfl
        | true => rw [hb] at hp2; exact nomatch hp2
      rw [h2] at h1
      exact h1.symm.trans hpq

end DesignKit
