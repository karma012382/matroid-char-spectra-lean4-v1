import DesignKit.Construct
set_option genInjectivity false
set_option genCtorIdx false
namespace DesignKit

theorem lt_dest {r s : Nat} (h : r < s) : ∃ d, s = r + d + 1 := by
  obtain ⟨d, hd⟩ := Nat.le.dest h
  exact ⟨d, by rw [← hd]; exact Nat.succ_add r d⟩

theorem parity_cases (n : Nat) : n % 2 = 0 ∨ n % 2 = 1 := by
  cases Nat.lt_succ_iff_lt_or_eq.1 (Nat.mod_lt n (Nat.succ_pos 1)) with
  | inl h => exact Or.inl (Nat.le_antisymm (Nat.le_of_lt_succ h) (Nat.zero_le _))
  | inr h => exact Or.inr h

theorem mod_of_shift {a n A B y : Nat} (h : a + n * A = n * B + y) (hy : y < n) : a % n = y := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le y) hy
  obtain ⟨c, hc⟩ := mod_spec a n
  have hr : a % n < n := Nat.mod_lt a hn
  generalize a % n = r at hc hr ⊢
  have e : n * (c + A) + r = n * B + y := by
    rw [← h, hc, Nat.mul_add, Nat.add_right_comm]
  exact (divmod_unique hr hy e).2

theorem lt_pred_of {a b N : Nat} (h : a < b) (hb : b < N+1) : a < N :=
  Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ hb)

theorem ring8 (x y z w a b c d : Int) (f g : E → E → E → E → E → E → E → E → E)
    (h : zeroP (E.sub (f (.v 0) (.v 1) (.v 2) (.v 3) (.v 4) (.v 5) (.v 6) (.v 7))
      (g (.v 0) (.v 1) (.v 2) (.v 3) (.v 4) (.v 5) (.v 6) (.v 7))).norm = true) :
    (f (.v 0) (.v 1) (.v 2) (.v 3) (.v 4) (.v 5) (.v 6) (.v 7)).ev (env [x, y, z, w, a, b, c, d])
      = (g (.v 0) (.v 1) (.v 2) (.v 3) (.v 4) (.v 5) (.v 6) (.v 7)).ev (env [x, y, z, w, a, b, c, d]) :=
  ringE _ _ _ h

theorem S_head (n : Nat) (f : Nat → Int) : S (n+1) f = f 0 + S n (fun i => f (i+1)) := by
  rw [S_skip (Nat.succ_pos n) f, zadd_comm]
  rw [S_congr (fun i _ => congrArg f (skip_of_ge (Nat.zero_le i)))]

theorem S_mul_S (m n : Nat) (f g : Nat → Int) :
    S m f * S n g = S m (fun i => S n (fun j => f i * g j)) := by
  rw [← S_mul_right]
  exact S_congr (fun i _ => (S_mul n (f i) g).symm)

theorem gram_sum (L N : Nat) (x : Nat → Int) (a : Nat → Nat → Int) :
    S L (fun l => S N (fun i => x i * a l i) * S N (fun i => x i * a l i))
      = S N (fun i => S N (fun i' => x i * x i' * S L (fun l => a l i * a l i'))) := by
  rw [S_congr (fun l _ => S_mul_S N N _ _), S_swap]
  apply S_congr
  intro i _
  rw [S_swap]
  apply S_congr
  intro i' _
  rw [← S_mul]
  exact S_congr (fun l _ => ring4 (x i) (a l i) (x i') (a l i')
    (fun x a y b => x * a * (y * b)) (fun x a y b => x * y * (a * b)) rfl)

theorem S_nonneg {n : Nat} {f : Nat → Int} (hf : ∀ i, i < n → ∃ m : Nat, f i = m) :
    ∃ m : Nat, S n f = m := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨m, hm⟩ := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    obtain ⟨p, hp⟩ := hf n (Nat.lt_succ_self n)
    exact ⟨m + p, by show S n f + f n = _; rw [hm, hp]; rfl⟩

theorem S_nonneg_zero {n : Nat} {f : Nat → Int} (hf : ∀ i, i < n → ∃ m : Nat, f i = m)
    (h : S n f = 0) : ∀ i, i < n → f i = 0 := by
  induction n with
  | zero => exact fun i hi => absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    obtain ⟨m, hm⟩ := S_nonneg (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    obtain ⟨p, hp⟩ := hf n (Nat.lt_succ_self n)
    have h1 : S n f + f n = 0 := h
    rw [hm, hp] at h1
    have h2 := Nat.add_eq_zero_iff.1 (zcast_inj (n := 0) h1)
    intro i hi
    cases Nat.lt_succ_iff_lt_or_eq.1 hi with
    | inl hlt => exact ih (fun i hi => hf i (Nat.lt_succ_of_lt hi)) (by rw [hm, h2.1]; rfl) i hlt
    | inr heq => rw [heq, hp, h2.2]; rfl

theorem bool_eq_of_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a with
  | true => exact (h.1 rfl).symm
  | false =>
    cases b with
    | true => exact h.2 rfl
    | false => rfl

theorem bor_left {a : Bool} (b : Bool) (h : a = true) : (a || b) = true := by rw [h]; rfl
theorem bor_right (a : Bool) {b : Bool} (h : b = true) : (a || b) = true := by
  rw [h]; cases a <;> rfl

theorem bor_cases {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a with
  | true => exact Or.inl rfl
  | false => exact Or.inr h

theorem allB_true {n : Nat} {f : Nat → Bool} (h : ∀ i, i < n → f i = true) : allB n f = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact band_intro (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem symmetric_bibd {A : Nat → Nat → Bool} {v k lam : Nat} (h : Is2Design A v v k lam)
    (hk : 2 ≤ k) : IsBIBD A v v k k lam :=
  { toIs2Design := h, deg_eq := fun _ hp => symmetric_deg h hk hp }

end DesignKit
