import DesignKit.LinAlg
set_option genInjectivity false
set_option genCtorIdx false
namespace DesignKit

def tr (A : Nat → Nat → Bool) : Nat → Nat → Bool := fun j p => A p j

noncomputable def deg (A : Nat → Nat → Bool) (b p : Nat) : Nat := cnt b (fun j => A p j)

noncomputable def size (A : Nat → Nat → Bool) (v j : Nat) : Nat := cnt v (fun p => A p j)

noncomputable def joint (A : Nat → Nat → Bool) (b p q : Nat) : Nat := cnt b (fun j => A p j && A q j)

noncomputable def meet (A : Nat → Nat → Bool) (v i j : Nat) : Nat := cnt v (fun p => A p i && A p j)

structure Is2Design (A : Nat → Nat → Bool) (v b k lam : Nat) : Prop where
  size_eq : ∀ j, j < b → size A v j = k
  joint_eq : ∀ p q, p < v → q < v → p ≠ q → joint A b p q = lam

structure IsBIBD (A : Nat → Nat → Bool) (v b r k lam : Nat) : Prop extends
    Is2Design A v b k lam where
  deg_eq : ∀ p, p < v → deg A b p = r

theorem deg_S (A : Nat → Nat → Bool) (b p : Nat) :
    (deg A b p : Int) = S b (fun j => ind (A p j)) := cnt_S _ _

theorem size_S (A : Nat → Nat → Bool) (v j : Nat) :
    (size A v j : Int) = S v (fun p => ind (A p j)) := cnt_S _ _

theorem joint_S (A : Nat → Nat → Bool) (b p q : Nat) :
    (joint A b p q : Int) = S b (fun j => ind (A p j) * ind (A q j)) := by
  rw [joint, cnt_S]; exact S_congr (fun j _ => ind_and _ _)

theorem meet_S (A : Nat → Nat → Bool) (v i j : Nat) :
    (meet A v i j : Int) = S v (fun p => ind (A p i) * ind (A p j)) := by
  rw [meet, cnt_S]; exact S_congr (fun j _ => ind_and _ _)

theorem joint_self (A : Nat → Nat → Bool) (b p : Nat) : joint A b p p = deg A b p :=
  cnt_congr (fun j _ => by cases A p j <;> rfl)

theorem meet_self (A : Nat → Nat → Bool) (v j : Nat) : meet A v j j = size A v j :=
  cnt_congr (fun p _ => by cases A p j <;> rfl)

theorem joint_comm (A : Nat → Nat → Bool) (b p q : Nat) : joint A b p q = joint A b q p :=
  cnt_congr (fun j _ => by cases A p j <;> cases A q j <;> rfl)

theorem meet_comm (A : Nat → Nat → Bool) (v i j : Nat) : meet A v i j = meet A v j i :=
  joint_comm (tr A) v i j

theorem flag_count (A : Nat → Nat → Bool) (v b : Nat) :
    S b (fun j => (size A v j : Int)) = S v (fun p => (deg A b p : Int)) := by
  rw [S_congr (fun j _ => size_S A v j), S_congr (fun p _ => deg_S A b p), S_swap]

theorem joint_sum (A : Nat → Nat → Bool) (v b p : Nat) :
    S v (fun q => (joint A b p q : Int)) = S b (fun j => ind (A p j) * (size A v j : Int)) := by
  rw [S_congr (fun q _ => joint_S A b p q), S_swap]
  exact S_congr (fun j _ => by rw [S_mul, size_S])

theorem joint_gram {A : Nat → Nat → Bool} {v b k lam : Nat} (h : Is2Design A v b k lam)
    {p q : Nat} (hp : p < v) (hq : q < v) :
    (joint A b p q : Int) = dl p q * ((deg A b p : Int) - lam) + lam := by
  by_cases e : p = q
  · subst e
    rw [joint_self, dl_self]
    exact ring2 (deg A b p : Int) (lam : Int) (fun r l => r) (fun r l => 1 * (r - l) + l) rfl
  · rw [h.joint_eq p q hp hq e, dl_ne e, zzero_mul, zzero_add]

theorem point_identityZ {A : Nat → Nat → Bool} {v b k lam : Nat} (h : Is2Design A v b k lam)
    {p : Nat} (hp : p < v) :
    (deg A b p : Int) * k = (deg A b p : Int) + lam * ((v : Int) - 1) := by
  have h1 := joint_sum A v b p
  have h2 : S b (fun j => ind (A p j) * (size A v j : Int)) = (deg A b p : Int) * k := by
    rw [deg_S, ← S_mul_right]
    exact S_congr (fun j hj => by rw [h.size_eq j hj])
  have h3 : S v (fun q => (joint A b p q : Int))
      = ((deg A b p : Int) - lam) + (v : Int) * lam := by
    rw [S_congr (fun q hq => joint_gram h hp hq), S_add, S_const,
      S_dl hp (fun _ => (deg A b p : Int) - lam)]
  rw [← h2, ← h1, h3]
  exact ring3 (deg A b p : Int) (lam : Int) (v : Int) (fun r l v => r - l + v * l)
    (fun r l v => r + l * (v - 1)) rfl

theorem zcast_pred {v : Nat} (hv : 0 < v) : ((v - 1 : Nat) : Int) = (v : Int) - 1 :=
  zcast_sub hv

theorem point_identity {A : Nat → Nat → Bool} {v b k lam : Nat} (h : Is2Design A v b k lam)
    {p : Nat} (hp : p < v) : deg A b p * k = deg A b p + lam * (v - 1) := by
  apply zcast_inj
  rw [Int.natCast_mul, Int.natCast_add, Int.natCast_mul,
    zcast_pred (Nat.lt_of_le_of_lt (Nat.zero_le p) hp)]
  exact point_identityZ h hp

theorem replication_const {A : Nat → Nat → Bool} {v b k lam : Nat} (h : Is2Design A v b k lam)
    (hk : 2 ≤ k) {p q : Nat} (hp : p < v) (hq : q < v) : deg A b p = deg A b q := by
  apply zcast_inj
  have h1 := point_identityZ h hp
  have h2 := point_identityZ h hq
  have hk' : ((k - 1 : Nat) : Int) ≠ 0 := zcast_ne_zero (Nat.le_sub_one_of_lt hk)
  apply zmul_left_cancel hk'
  rw [zcast_pred (Nat.lt_of_lt_of_le (Nat.succ_pos 1) hk)]
  exact lc2 h1 h2 1 (-1) (ring5 (deg A b p : Int) (deg A b q : Int) (k : Int) (lam : Int) (v : Int)
    (fun r s k _ _ => (k - 1) * r - (k - 1) * s)
    (fun r s k l v => 1 * (r * k - (r + l * (v - 1))) + -1 * (s * k - (s + l * (v - 1)))) rfl)

theorem Is2Design.toBIBD {A : Nat → Nat → Bool} {v b k lam : Nat} (h : Is2Design A v b k lam)
    (hk : 2 ≤ k) (hv : 0 < v) : IsBIBD A v b (deg A b 0) k lam :=
  { h with deg_eq := fun _ hp => replication_const h hk hp hv }

theorem bk_eq_vr {A : Nat → Nat → Bool} {v b r k lam : Nat} (h : IsBIBD A v b r k lam) :
    b * k = v * r := by
  apply zcast_inj
  have h1 := flag_count A v b
  rw [S_congr (fun j hj => zcast_eq (h.size_eq j hj)), S_const,
    S_congr (fun p hp => zcast_eq (h.deg_eq p hp)), S_const] at h1
  exact h1

theorem lam_pred_eq {A : Nat → Nat → Bool} {v b r k lam : Nat} (h : IsBIBD A v b r k lam)
    (hv : 0 < v) : lam * (v - 1) = r * (k - 1) := by
  have h1 := point_identity h.toIs2Design hv
  rw [h.deg_eq 0 hv] at h1
  cases k with
  | zero =>
    rw [Nat.mul_zero] at h1
    have h2 := Nat.add_eq_zero_iff.1 h1.symm
    rw [h2.1, h2.2, Nat.zero_mul]
  | succ k =>
    rw [Nat.mul_succ, Nat.add_comm] at h1
    exact (nadd_left_cancel h1).symm

theorem pair_count_total {A : Nat → Nat → Bool} {v b r k lam : Nat} (h : IsBIBD A v b r k lam) :
    b * (k * (k - 1)) = lam * (v * (v - 1)) := by
  cases Nat.eq_zero_or_pos v with
  | inl h0 =>
    have := bk_eq_vr h
    rw [h0, Nat.zero_mul] at this
    rw [← nmul_assoc, this, h0, Nat.zero_mul, Nat.zero_mul, Nat.mul_zero]
  | inr hv =>
    rw [← nmul_assoc, bk_eq_vr h, nmul_assoc, ← lam_pred_eq h hv, ← nmul_assoc, ← nmul_assoc,
      Nat.mul_comm v lam]

theorem admissible {A : Nat → Nat → Bool} {v b r k lam : Nat} (h : IsBIBD A v b r k lam)
    (hv : 0 < v) : (k - 1) ∣ lam * (v - 1) ∧ (k * (k - 1)) ∣ lam * (v * (v - 1)) :=
  ⟨⟨r, by rw [lam_pred_eq h hv, Nat.mul_comm]⟩, ⟨b, by rw [← pair_count_total h, Nat.mul_comm]⟩⟩

theorem size_le (A : Nat → Nat → Bool) (v j : Nat) : size A v j ≤ v := cnt_le _ _
theorem deg_le (A : Nat → Nat → Bool) (b p : Nat) : deg A b p ≤ b := cnt_le _ _
theorem joint_le_deg (A : Nat → Nat → Bool) (b p q : Nat) : joint A b p q ≤ deg A b p :=
  cnt_mono (fun _ _ h => band_left h)

def compl (A : Nat → Nat → Bool) : Nat → Nat → Bool := fun p j => !(A p j)

theorem compl_joint (A : Nat → Nat → Bool) (b p q : Nat) :
    joint (compl A) b p q + (deg A b p + deg A b q) = b + joint A b p q := by
  apply zcast_inj
  rw [Int.natCast_add, Int.natCast_add, Int.natCast_add, joint_S, joint_S, deg_S, deg_S,
    ← S_add, ← S_add]
  have hb : (b : Int) = S b (fun _ => 1) := by rw [S_const, zmul_one]
  rw [hb, ← S_add]
  apply S_congr
  intro j _
  show ind (!(A p j)) * ind (!(A q j)) + (ind (A p j) + ind (A q j)) = 1 + ind (A p j) * ind (A q j)
  rw [ind_not, ind_not]
  exact ring2 (ind (A p j)) (ind (A q j)) (fun a b => (1 - a) * (1 - b) + (a + b))
    (fun a b => 1 + a * b) rfl

theorem complement {A : Nat → Nat → Bool} {v b r k lam : Nat} (h : IsBIBD A v b r k lam) :
    IsBIBD (compl A) v b (b - r) (v - k) (b + lam - 2 * r) where
  size_eq j hj := by
    have h1 : size (compl A) v j + size A v j = v := cnt_not v (fun p => A p j)
    rw [h.size_eq j hj] at h1
    exact (nsub_eq_of_eq_add h1.symm).symm
  deg_eq p hp := by
    have h1 : deg (compl A) b p + deg A b p = b := cnt_not b (fun j => A p j)
    rw [h.deg_eq p hp] at h1
    exact (nsub_eq_of_eq_add h1.symm).symm
  joint_eq p q hp hq hne := by
    have h1 := compl_joint A b p q
    rw [h.deg_eq p hp, h.deg_eq q hq, h.joint_eq p q hp hq hne, ← Nat.two_mul] at h1
    exact (nsub_eq_of_eq_add h1.symm).symm

theorem compl_compl (A : Nat → Nat → Bool) (p j : Nat) : compl (compl A) p j = A p j := by
  show (!(!(A p j))) = A p j
  cases A p j <;> rfl

def IsSTS (A : Nat → Nat → Bool) (v b : Nat) : Prop := Is2Design A v b 3 1

theorem sts_rep {A : Nat → Nat → Bool} {v b : Nat} (h : IsSTS A v b) (hv : 0 < v) :
    v = 2 * deg A b 0 + 1 := by
  have h1 := point_identity h hv
  rw [Nat.one_mul, Nat.mul_succ, Nat.add_comm] at h1
  have h2 := nadd_left_cancel h1
  rw [Nat.mul_comm 2, h2, Nat.sub_one_add_one_eq_of_pos hv]

theorem sts_blocks {A : Nat → Nat → Bool} {v b : Nat} (h : IsSTS A v b) (hv : 0 < v) :
    6 * b = v * (v - 1) := by
  have h1 := pair_count_total (h.toBIBD (Nat.le_succ 2) hv)
  rw [Nat.one_mul] at h1
  rw [← h1, Nat.mul_comm]

theorem sts_necessary {A : Nat → Nat → Bool} {v b : Nat} (h : IsSTS A v b) (hv : 0 < v) :
    2 ∣ v - 1 ∧ 6 ∣ v * (v - 1) ∧ (v % 6 = 1 ∨ v % 6 = 3) := by
  have hr := sts_rep h hv
  have hb := sts_blocks h hv
  refine ⟨⟨deg A b 0, by rw [hr]; exact nadd_sub_cancel _ 1⟩, ⟨b, hb.symm⟩, ?_⟩
  have hbk := bk_eq_vr (h.toBIBD (Nat.le_succ 2) hv)

  generalize deg A b 0 = r at hr hbk
  obtain ⟨t, ht⟩ := mod_spec r 3
  have hlt : r % 3 < 3 := Nat.mod_lt r (Nat.succ_pos 2)
  generalize r % 3 = s at ht hlt
  match s, hlt with
  | 0, _ =>
    left
    refine mod_eq_of (q := t) ?_ (by decide)
    rw [hr, ht]
    exact zcast_inj (ring1 (t : Int) (fun t => 2 * (3 * t + 0) + 1) (fun t => 6 * t + 1) rfl)
  | 1, _ =>
    right
    refine mod_eq_of (q := t) ?_ (by decide)
    rw [hr, ht]
    exact zcast_inj (ring1 (t : Int) (fun t => 2 * (3 * t + 1) + 1) (fun t => 6 * t + 3) rfl)
  | 2, _ =>
    exfalso

    have e : v * r = 3 * (6 * (t * t) + 9 * t + 3) + 1 := by
      rw [hr, ht]
      exact zcast_inj (ring1 (t : Int) (fun t => (2 * (3 * t + 2) + 1) * (3 * t + 2))
        (fun t => 3 * (6 * (t * t) + 9 * t + 3) + 1) rfl)
    rw [e, Nat.mul_comm] at hbk
    exact nomatch (divmod_unique (n := 3) (r := 0) (by decide) (by decide) hbk).2
  | s+3, hlt => exact absurd hlt (Nat.not_lt_of_le (Nat.le_add_left 3 s))

end DesignKit
