import DesignKit.Sum
set_option genInjectivity false
set_option genCtorIdx false
namespace DesignKit

noncomputable def mm (n : Nat) (A B : Nat → Nat → Int) : Nat → Nat → Int :=
  fun i k => S n (fun j => A i j * B j k)

theorem mm_assoc (m n : Nat) (A B C : Nat → Nat → Int) (i k : Nat) :
    mm n (mm m A B) C i k = mm m A (mm n B C) i k := by
  show S n (fun j => S m (fun l => A i l * B l j) * C j k)
    = S m (fun l => A i l * S n (fun j => B l j * C j k))
  rw [S_congr (fun j _ => (S_mul_right m (C j k) (fun l => A i l * B l j)).symm), S_swap]
  apply S_congr
  intro l _
  rw [← S_mul]
  exact S_congr (fun j _ => zmul_assoc _ _ _)

theorem mm_congr_left {n i k : Nat} {A A' B : Nat → Nat → Int}
    (h : ∀ j, j < n → A i j = A' i j) : mm n A B i k = mm n A' B i k :=
  S_congr (fun j hj => by rw [h j hj])

theorem mm_congr_right {n i k : Nat} {A B B' : Nat → Nat → Int}
    (h : ∀ j, j < n → B j k = B' j k) : mm n A B i k = mm n A B' i k :=
  S_congr (fun j hj => by rw [h j hj])

theorem exists_kernel : ∀ (m n : Nat), m < n → ∀ M : Nat → Nat → Int,
    ∃ x : Nat → Int, (∃ i, i < n ∧ x i ≠ 0) ∧ ∀ j, j < m → S n (fun i => x i * M i j) = 0
  | 0, _, h, _ => ⟨fun _ => 1, ⟨0, h, Int.one_ne_zero⟩, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | m+1, 0, h, _ => absurd h (Nat.not_lt_zero _)
  | m+1, n+1, h, M => by

    cases search (n+1) (fun i => !(isZ (M i m))) with
    | inr hall =>
      obtain ⟨x, hx, hsol⟩ := exists_kernel m (n+1) (Nat.lt_of_succ_lt h) M
      refine ⟨x, hx, fun j hj => ?_⟩
      cases Nat.lt_succ_iff_lt_or_eq.1 hj with
      | inl hlt => exact hsol j hlt
      | inr heq =>
        subst heq
        apply S_eq_zero
        intro i hi
        have hz : isZ (M i j) = true := by
          have := hall i hi
          cases hb : isZ (M i j) with
          | true => rfl
          | false => have h2 : (!(isZ (M i j))) = false := this; rw [hb] at h2; exact nomatch h2
        rw [isZ_eq hz, zmul_zero]
    | inl hex =>
      obtain ⟨p, hp, hpv⟩ := hex
      have hpne : M p m ≠ 0 := by
        intro e
        have h2 : (!(isZ (M p m))) = true := hpv
        rw [e] at h2; exact nomatch h2

      obtain ⟨y, ⟨i0, hi0, hy0⟩, hsol⟩ :=
        exists_kernel m n (Nat.lt_of_succ_lt_succ h)
          (fun i j => M p m * M (skip p i) j - M (skip p i) m * M p j)
      let T : Int := S n (fun i => y i * M (skip p i) m)
      let x : Nat → Int := fun q => if q = p then -T else M p m * y (unskip p q)
      have hxs : ∀ i, x (skip p i) = M p m * y i := by
        intro i
        show (if skip p i = p then -T else M p m * y (unskip p (skip p i))) = _
        rw [ite_eq_right (skip_ne p i), unskip_skip]
      have hxp : x p = -T := ite_eq_left rfl

      have hval : ∀ j, S (n+1) (fun i => x i * M i j)
          = S n (fun i => y i * (M p m * M (skip p i) j - M (skip p i) m * M p j)) := by
        intro j
        rw [S_skip hp, hxp]
        have e1 : S n (fun i => x (skip p i) * M (skip p i) j)
            = S n (fun i => M p m * (y i * M (skip p i) j)) :=
          S_congr (fun i _ => by rw [hxs]; exact zmul_assoc _ _ _)
        have e2 : S n (fun i => y i * (M p m * M (skip p i) j - M (skip p i) m * M p j))
            = S n (fun i => M p m * (y i * M (skip p i) j))
              - S n (fun i => y i * M (skip p i) m * M p j) := by
          rw [← S_sub]
          exact S_congr (fun i _ =>
            ring5 (y i) (M p m) (M (skip p i) j) (M (skip p i) m) (M p j)
              (fun y a b c d => y * (a * b - c * d)) (fun y a b c d => a * (y * b) - y * c * d) rfl)
        rw [e1, e2, S_mul_right, zneg_mul, Int.sub_eq_add_neg]
      refine ⟨x, ⟨skip p i0, skip_lt hi0, ?_⟩, fun j hj => ?_⟩
      · rw [hxs]; exact zmul_ne_zero hpne hy0
      · rw [hval]
        cases Nat.lt_succ_iff_lt_or_eq.1 hj with
        | inl hlt => exact hsol j hlt
        | inr heq =>
          subst heq
          apply S_eq_zero
          intro i _
          exact ring3 (y i) (M p j) (M (skip p i) j) (fun y a b => y * (a * b - b * a))
            (fun _ _ _ => 0) rfl

def RowsIndep (M : Nat → Nat → Int) (v b : Nat) : Prop :=
  ∀ x : Nat → Int, (∀ j, j < b → S v (fun i => x i * M i j) = 0) → ∀ i, i < v → x i = 0

theorem rank_le {M : Nat → Nat → Int} {v b : Nat} (h : RowsIndep M v b) : v ≤ b := by
  apply Nat.le_of_not_lt
  intro hlt
  obtain ⟨x, ⟨i, hi, hxi⟩, hsol⟩ := exists_kernel b v hlt M
  exact hxi (h x hsol i hi)

theorem cols_indep_of_rows {M : Nat → Nat → Int} {n : Nat} (h : RowsIndep M n n)
    (d : Nat → Int) (hd : ∀ i, i < n → S n (fun j => M i j * d j) = 0) :
    ∀ j, j < n → d j = 0 := by

  let M' : Nat → Nat → Int := fun i j => if i < n then M i j else d j
  have hM : ∀ i, i < n → ∀ j, M' i j = M i j := fun i hi j => ite_eq_left hi
  have hMn : ∀ j, M' n j = d j := fun j => ite_eq_right (Nat.lt_irrefl n)
  obtain ⟨x, ⟨i, hi, hxi⟩, hsol⟩ := exists_kernel n (n+1) (Nat.lt_succ_self n) M'
  have hsol' : ∀ j, j < n → S n (fun i => x i * M i j) + x n * d j = 0 := by
    intro j hj
    have h1 : S n (fun i => x i * M' i j) + x n * M' n j = 0 := hsol j hj
    rw [hMn, S_congr (fun i hi => by rw [hM i hi j])] at h1
    exact h1

  have hsum : S n (fun j => (S n (fun i => x i * M i j) + x n * d j) * d j) = 0 :=
    S_eq_zero (fun j hj => by rw [hsol' j hj, zzero_mul])
  have hsplit : S n (fun j => (S n (fun i => x i * M i j) + x n * d j) * d j)
      = x n * S n (fun j => d j * d j) := by
    have e1 : S n (fun j => (S n (fun i => x i * M i j) + x n * d j) * d j)
        = S n (fun j => S n (fun i => x i * M i j) * d j) + S n (fun j => x n * (d j * d j)) := by
      rw [← S_add]
      exact S_congr (fun j _ => by rw [zadd_mul, zmul_assoc (x n)])
    have e2 : S n (fun j => S n (fun i => x i * M i j) * d j) = 0 := by
      have : S n (fun j => mm n (fun _ i => x i) M 0 j * d j)
          = S n (fun i => x i * S n (fun j => M i j * d j)) :=
        mm_assoc n n (fun _ i => x i) M (fun j _ => d j) 0 0
      refine Eq.trans this (S_eq_zero (fun i hi => ?_))
      rw [hd i hi, zmul_zero]
    rw [e1, e2, zzero_add, S_mul]
  rw [hsplit] at hsum
  cases zmul_eq_zero hsum with
  | inr hdd => exact S_sq_zero hdd
  | inl hxn =>
    have hx0 : ∀ i, i < n → x i = 0 := by
      apply h x
      intro j hj
      have := hsol' j hj
      rw [hxn, zzero_mul, zadd_zero] at this; exact this
    cases Nat.lt_succ_iff_lt_or_eq.1 hi with
    | inl hlt => exact absurd (hx0 i hlt) hxi
    | inr heq => rw [heq] at hxi; exact absurd hxn hxi

theorem rowsIndep_of_right_inv {M N : Nat → Nat → Int} {v b : Nat} {c : Int} (hc : c ≠ 0)
    (h : ∀ i k, i < v → k < v → mm b M N i k = c * dl i k) : RowsIndep M v b := by
  intro x hx k hk
  apply zeq_zero_of_mul hc
  have e : S b (fun j => S v (fun i => x i * M i j) * N j k)
      = S v (fun i => x i * mm b M N i k) := mm_assoc v b (fun _ i => x i) M N 0 k
  have e0 : S b (fun j => S v (fun i => x i * M i j) * N j k) = 0 :=
    S_eq_zero (fun j hj => by rw [hx j hj, zzero_mul])
  have e1 : S v (fun i => x i * mm b M N i k) = c * x k := by
    rw [← S_dl_right hk x, ← S_mul]
    exact S_congr (fun i hi => by rw [h i k hi hk, zmul_left_comm])
  rw [← e1, ← e, e0]

theorem left_inv_of_right_inv {M N : Nat → Nat → Int} {n : Nat} {c : Int} (hc : c ≠ 0)
    (h : ∀ i k, i < n → k < n → mm n M N i k = c * dl i k) :
    ∀ i k, i < n → k < n → mm n N M i k = c * dl i k := by
  intro i k hi hk
  apply zeq_of_sub
  refine cols_indep_of_rows (rowsIndep_of_right_inv hc h)
    (fun j => mm n N M j k - c * dl j k) (fun l hl => ?_) i hi

  have e1 : S n (fun j => M l j * (mm n N M j k - c * dl j k))
      = S n (fun j => M l j * mm n N M j k) - S n (fun j => c * (M l j * dl j k)) := by
    rw [← S_sub]
    exact S_congr (fun j _ => ring4 (M l j) (mm n N M j k) c (dl j k)
      (fun a b c d => a * (b - c * d)) (fun a b c d => a * b - c * (a * d)) rfl)
  have e2 : S n (fun j => M l j * mm n N M j k) = c * M l k := by
    have : mm n M (mm n N M) l k = mm n (mm n M N) M l k := (mm_assoc n n M N M l k).symm
    refine Eq.trans this ?_
    show S n (fun j => mm n M N l j * M j k) = _
    rw [← S_dl hl (fun j => M j k), ← S_mul]
    exact S_congr (fun j hj => by rw [h l j hl hj, zmul_assoc])
  rw [e1, e2, S_mul, S_dl_right hk, zsub_self]

end DesignKit
