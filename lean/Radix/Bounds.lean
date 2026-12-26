import Radix.Axis1
import Radix.Axis2
set_option genInjectivity false
set_option genCtorIdx false
namespace Radix
open LiftP DesignKit

def lg2 (n : Nat) : Nat := digits 2 n - 1

def bry (p : Nat) : Nat := 2 * lg2 (p + 1) + 6

def MLe (p m : Nat) : Prop := ∃ C, Q44S p C ∧ C.n ≤ m

def IsM (p m : Nat) : Prop := (∃ C, Q44S p C ∧ C.n = m) ∧ ∀ C, Q44S p C → m ≤ C.n

theorem IsM.le {p m u : Nat} (h : IsM p m) (hu : MLe p u) : m ≤ u := by
  obtain ⟨C, h1, h2⟩ := hu
  exact Nat.le_trans (h.2 C h1) h2

theorem pow_add' (b m : Nat) : ∀ n, b^(m+n) = b^m * b^n
  | 0 => (Nat.mul_one _).symm
  | n+1 => by
    show b^(m+n) * b = b^m * (b^n * b)
    rw [pow_add' b m n, nmul_assoc]

theorem pow_mul' (b e : Nat) : ∀ k, (b^e)^k = b^(e*k)
  | 0 => rfl
  | k+1 => by
    show (b^e)^k * b^e = b^(e*k+e)
    rw [pow_mul' b e k, pow_add']

theorem lg2_spec {n : Nat} (h : 1 ≤ n) : digits 2 n = lg2 n + 1 ∧ 2^(lg2 n) ≤ n ∧ n < 2^(lg2 n + 1) := by
  obtain ⟨t, e, h1, h2⟩ := digits_succ (B := 2) (Nat.le_refl 2) h
  have e2 : lg2 n = t := by show digits 2 n - 1 = t; rw [e]; rfl
  rw [e2]; exact ⟨e, h1, h2⟩

theorem lg2_ge {n k : Nat} (h : 2^k ≤ n) : k ≤ lg2 n := by
  have hn : 1 ≤ n := Nat.le_trans (pow_pos' (Nat.succ_pos 1) k) h
  cases Nat.lt_or_ge (lg2 n) k with
  | inr h' => exact h'
  | inl h' =>
    have h1 := (lg2_spec hn).2.2
    exact absurd (Nat.lt_of_lt_of_le h1 (Nat.le_trans (pow_mono (Nat.succ_pos 1) k h') h)) (Nat.lt_irrefl n)

theorem cfg_le_of_pow {p B k : Nat} (hp : IsPrime p) (hB : 2 ≤ B) (hBp : B + 2 ≤ p) (h : p ≤ B^k) :
    (cfg p B).n ≤ 2 * B + 6 + k := by
  have hlt : p < B^k := by
    refine Nat.lt_of_le_of_ne h (fun e => ?_)
    cases k with
    | zero => rw [e] at hp; exact Nat.lt_irrefl 1 hp.1
    | succ k =>
      have hd : B ∣ p := ⟨B^k, by rw [e]; exact Nat.mul_comm _ _⟩
      cases hp.2 B hd with
      | inl e1 => rw [e1] at hB; exact Nat.lt_irrefl 1 hB
      | inr e1 => rw [e1] at hBp; exact absurd hBp (Nat.not_le_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self p)))
  exact Nat.add_le_add_left (digits_le hB hlt) _

theorem mle_of_pow {p B k : Nat} (hp : IsPrime p) (hB : 2 ≤ B) (hBp : B + 2 ≤ p) (h : p ≤ B^k) :
    MLe p (2 * B + 6 + k) := ⟨cfg p B, cfg_q44 hp hB hBp, cfg_le_of_pow hp hB hBp h⟩

theorem mle_self_pow {p B s : Nat} (hp : IsPrime p) (hB : 2 ≤ B) (hBp : B + 2 ≤ p) (h : p ≤ B^(s*B)) :
    MLe p ((s + 2) * B + 6) := by
  have h1 := mle_of_pow hp hB hBp h
  have e : 2 * B + 6 + s * B = (s + 2) * B + 6 := by nring [s, B]
  rw [e] at h1; exact h1

theorem small2 : Q44S 2 (cfgAt 151) ∧ (cfgAt 151).n = 7 := ⟨⟨simpleB_spec (by decide +kernel), axisB_pairs.1.1⟩, rfl⟩
theorem small3 : Q44S 3 (cfgAt 161) ∧ (cfgAt 161).n = 9 := ⟨⟨simpleB_spec (by decide +kernel), axisB_pairs.2.1.1⟩, rfl⟩
theorem small5 : Q44S 5 (cfgAt 59) ∧ (cfgAt 59).n = 10 :=
  ⟨⟨simpleB_spec (by decide +kernel), axisB_pairs.2.2.2.2.1.1⟩, rfl⟩

theorem small_chk : allN (fun p => Nat.ble p 6 || Nat.blt (n22 p) (bry p)) 100 = true := by decide +kernel

theorem beats_big {p : Nat} (h : 100 ≤ p) : (cfg p 2).n < bry p := by
  have hp1 : 1 ≤ p := Nat.le_trans (Nat.succ_pos _) h
  have s1 := lg2_spec hp1
  have h64 : 2^6 ≤ p := Nat.le_trans (Nat.le_of_ble_eq_true rfl) h
  have h6 : 6 ≤ lg2 p := lg2_ge h64
  have hle : lg2 p ≤ lg2 (p+1) := lg2_ge (Nat.le_trans s1.2.1 (Nat.le_succ p))
  show 2 * 2 + 6 + digits 2 p < 2 * lg2 (p+1) + 6
  rw [s1.1]
  generalize lg2 (p+1) = y at hle ⊢
  generalize lg2 p = x at hle h6 ⊢
  lin [x, y] using h6, hle, hle

theorem beats {p : Nat} (hp : IsPrime p) (h5 : p ≠ 5) : ∃ C, Q44S p C ∧ C.n < bry p := by
  cases Nat.lt_or_ge p 100 with
  | inr h => exact ⟨cfg p 2, cfg_q44 hp (Nat.le_refl 2) (Nat.le_trans (Nat.le_of_ble_eq_true rfl) h), beats_big h⟩
  | inl h =>
    cases Nat.lt_or_ge p 7 with
    | inr h7 =>
      obtain ⟨C, w⟩ := axis1 hp h7 h
      refine ⟨C, w.q44s, ?_⟩
      rw [w.count]
      cases orT (allN_spec small_chk p h) with
      | inl h' => exact absurd (Nat.le_of_ble_eq_true h') (Nat.not_le_of_lt h7)
      | inr h' => exact bltT h'
    | inl h7 =>
      match p, hp, h5, h7 with
      | 0, hp, _, _ => exact absurd hp.1 (Nat.not_succ_le_zero 1)
      | 1, hp, _, _ => exact absurd hp.1 (Nat.lt_irrefl 1)
      | 2, _, _, _ => exact ⟨_, small2.1, ltB (k := 7) (n := bry 2) rfl⟩
      | 3, _, _, _ => exact ⟨_, small3.1, ltB (k := 9) (n := bry 3) rfl⟩
      | 4, hp, _, _ =>
        cases hp.2 2 ⟨2, rfl⟩ with
        | inl e => exact absurd e (by decide)
        | inr e => exact absurd e (by decide)
      | 5, _, h5, _ => exact absurd rfl h5
      | 6, hp, _, _ =>
        cases hp.2 2 ⟨3, rfl⟩ with
        | inl e => exact absurd e (by decide)
        | inr e => exact absurd e (by decide)
      | n+7, _, _, h7 => exact absurd h7 (Nat.not_lt_of_le (Nat.le_add_left 7 n))

theorem mle_bry {p : Nat} (hp : IsPrime p) : MLe p (bry p) := by
  cases Nat.decEq p 5 with
  | isTrue e => rw [e]; exact ⟨_, small5.1, Nat.le_of_eq small5.2⟩
  | isFalse h5 =>
    obtain ⟨C, h1, h2⟩ := beats hp h5
    exact ⟨C, h1, Nat.le_of_lt h2⟩

theorem min_lt_bry {p m : Nat} (hp : IsPrime p) (h5 : p ≠ 5) (hm : IsM p m) : m < bry p := by
  obtain ⟨C, h1, h2⟩ := beats hp h5
  exact Nat.lt_of_le_of_lt (hm.2 C h1) h2

theorem cfg_two_pow {p e : Nat} (hp : IsPrime p) (he : 1 ≤ e) (hBp : 2^e + 2 ≤ p) :
    Q44S p (cfg p (2^e)) ∧ ∃ q, (cfg p (2^e)).n ≤ 2 * 2^e + 7 + q ∧ e * q ≤ lg2 p := by
  have hB : 2 ≤ 2^e := by
    have := pow_mono (B := 2) (Nat.succ_pos 1) e he
    exact this
  refine ⟨cfg_q44 hp hB hBp, lg2 p / e, ?_, ?_⟩
  · have s1 := lg2_spec (Nat.le_of_succ_le hp.1)
    obtain ⟨r, hlt, hr⟩ := div_spec (lg2 p) he
    have h1 : lg2 p + 1 ≤ e * (lg2 p / e + 1) := by
      generalize lg2 p / e = q at hr ⊢
      rw [hr]
      show e * q + r + 1 ≤ e * q + e
      exact Nat.add_le_add_left hlt (e * q)
    have h2 : p ≤ (2^e)^(lg2 p / e + 1) := by
      rw [pow_mul']
      exact Nat.le_of_lt (Nat.lt_of_lt_of_le s1.2.2 (pow_mono (Nat.succ_pos 1) _ h1))
    have h3 := cfg_le_of_pow hp hB hBp h2
    have h4 : 2 * 2^e + 6 + (lg2 p / e + 1) = 2 * 2^e + 7 + lg2 p / e := by nring [2^e, lg2 p / e]
    rw [h4] at h3; exact h3
  · obtain ⟨r, _, h⟩ := div_spec (lg2 p) he
    generalize lg2 p / e = q at h ⊢
    rw [h]; exact Nat.le_add_right _ _

theorem two_mul_le_pow : ∀ i : Nat, 2 * i ≤ 2^i
  | 0 => Nat.zero_le _
  | 1 => Nat.le_refl _
  | i+2 => by
    have ih := two_mul_le_pow (i+1)
    have h1 : 2 ≤ 2^(i+1) := pow_mono (B := 2) (s := 1) (Nat.succ_pos 1) (i+1) (Nat.succ_le_succ (Nat.zero_le i))
    show 2 * (i+2) ≤ 2^(i+1) * 2
    generalize 2^(i+1) = x at ih h1 ⊢
    lin [i, x] using ih, h1

theorem half_cases : ∀ n : Nat, ∃ i, n = 2 * i ∨ n = 2 * i + 1
  | 0 => ⟨0, .inl rfl⟩
  | n+1 => by
    obtain ⟨i, h⟩ := half_cases n
    cases h with
    | inl h => exact ⟨i, .inr (by rw [h])⟩
    | inr h => exact ⟨i+1, .inl (by rw [h]; rfl)⟩

theorem half_exp {l : Nat} (h : 1 ≤ l) : ∃ e, 1 ≤ e ∧ e ≤ l ∧ l ≤ 2 * e ∧ (2 * 2^e + 7) * l ≤ 6 * 2^l := by
  obtain ⟨i, hi⟩ := half_cases l
  have hx := two_mul_le_pow i
  cases hi with
  | inl e0 =>
    cases i with
    | zero => rw [e0] at h; exact absurd h (Nat.not_succ_le_zero 0)
    | succ i =>
      have h2 : 2 ≤ 2^(i+1) := pow_mono (B := 2) (s := 1) (Nat.succ_pos 1) (i+1) (Nat.succ_le_succ (Nat.zero_le i))
      refine ⟨i+1, Nat.succ_le_succ (Nat.zero_le i), by rw [e0]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos 1),
        Nat.le_of_eq e0, ?_⟩
      have e3 : 2^l = 2^(i+1) * 2^(i+1) := by
        rw [e0, ← pow_add']; exact congrArg (fun t => 2^t) (by nring [i])
      rw [e3, e0]
      generalize 2^(i+1) = x at hx h2 ⊢
      have a1 := Nat.mul_le_mul_left (2 * x + 7) hx
      have a2 := Nat.mul_le_mul_left x h2
      lin [i, x] using a1, a2, a2, a2, a2
  | inr e0 =>
    cases i with
    | zero => rw [e0]; exact ⟨1, Nat.le_refl 1, Nat.le_refl 1, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
    | succ i =>
      have h2 : 2 ≤ 2^(i+1) := pow_mono (B := 2) (s := 1) (Nat.succ_pos 1) (i+1) (Nat.succ_le_succ (Nat.zero_le i))
      refine ⟨i+2, Nat.succ_le_succ (Nat.zero_le _), by rw [e0]; lin [i], by rw [e0]; lin [i], ?_⟩
      have e3 : 2^l = 2^(i+1) * 2^(i+1) * 2 := by
        rw [e0, ← pow_add']
        show 2^(2 * (i+1)) * 2 = 2^(i+1+(i+1)) * 2
        exact congrArg (fun t => 2^t * 2) (by nring [i])
      have e4 : 2^(i+2) = 2^(i+1) * 2 := rfl
      rw [e3, e4, e0]
      generalize 2^(i+1) = x at hx h2 ⊢
      obtain ⟨y, hy⟩ := Nat.le.dest h2
      rw [← hy] at hx ⊢
      have a1 := Nat.mul_le_mul_left (4 * (2 + y) + 7) hx
      lin [i, y, y * y] using a1

theorem loglog {p : Nat} (hp : IsPrime p) (h5 : 5 ≤ p) :
    ∃ C, Q44S p C ∧ C.n * lg2 (lg2 p) ≤ 8 * lg2 p := by
  have s1 := lg2_spec (Nat.le_of_succ_le hp.1)
  have hL : 2 ≤ lg2 p := lg2_ge (Nat.le_trans (Nat.le_of_ble_eq_true rfl) h5)
  have s2 := lg2_spec (Nat.le_of_succ_le hL)
  have hl : 1 ≤ lg2 (lg2 p) := lg2_ge hL
  obtain ⟨e, he1, hel, hle, hk⟩ := half_exp hl
  have hB : 2^e + 2 ≤ p := by
    have h1 : 2^e ≤ lg2 p := Nat.le_trans (pow_mono (Nat.succ_pos 1) _ hel) s2.2.1
    refine Nat.le_trans ?_ s1.2.1
    have h3 : ∀ L, 2 ≤ L → L + 2 ≤ 2^L := by
      intro L hL
      obtain ⟨c, hc⟩ := Nat.le.dest hL
      have hc' : c + 2 = L := by rw [← hc]; exact Nat.add_comm c 2
      rw [← hc']
      have h4 := two_mul_le_pow (c+1)
      show c + 2 + 2 ≤ 2^(c+1) * 2
      lin [c, 2^(c+1)] using h4, h4
    exact Nat.le_trans (Nat.add_le_add_right h1 2) (h3 _ hL)
  obtain ⟨hQ, q, hn, hq⟩ := cfg_two_pow hp he1 hB
  refine ⟨_, hQ, ?_⟩
  have a1 := Nat.mul_le_mul_right (lg2 (lg2 p)) hn
  have a2 := Nat.mul_le_mul_right q hle
  have a3 := s2.2.1
  refine Nat.le_trans a1 ?_
  generalize 2^(lg2 (lg2 p)) = X at hk a3
  generalize lg2 (lg2 p) = l at hk a2 ⊢
  generalize lg2 p = L at hq a3 ⊢
  generalize 2^e = y at hk ⊢
  lin [y, l, q, e, L, X] using hk, a2, hq, hq, a3, a3, a3, a3, a3, a3

theorem below_linear (r : Nat) {p : Nat} (hp : IsPrime p) (h : 2^(2^(8*r)) ≤ p) (h5 : 5 ≤ p) :
    ∃ C, Q44S p C ∧ r * C.n ≤ lg2 p := by
  obtain ⟨C, hQ, hn⟩ := loglog hp h5
  refine ⟨C, hQ, ?_⟩
  have h1 : 8 * r ≤ lg2 (lg2 p) := lg2_ge (lg2_ge h)
  have h2 := Nat.mul_le_mul_left C.n h1
  have h3 : 8 * (r * C.n) ≤ 8 * lg2 p := by
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans h2 hn)
    nring [r, C.n]
  exact Nat.le_of_mul_le_mul_left h3 (Nat.succ_pos 7)

end Radix
