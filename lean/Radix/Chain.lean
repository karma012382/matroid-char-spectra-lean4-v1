import Radix.Space
import NatCore
set_option genInjectivity false
set_option genCtorIdx false
namespace Radix
open DesignKit

def oddB : Nat → Bool
  | 0 => false
  | n+1 => !oddB n

def redN (B : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | j+1, N => match oddB (j+1) with
    | true => (N + (B - 1)) / B
    | false => N / B

def cv (B : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | t+1, N, j => match Nat.beq j (t+1) with
    | true => N
    | false => cv B t (redN B t N) j

structure Ch (B t N : Nat) (b : Nat → Nat) : Prop where
  b0 : b 0 = 0
  top : b t = N
  ev : ∀ j, j < t → oddB j = false → ∃ d, b (j+1) = B * b j + d ∧ d ≤ B
  od : ∀ j, j < t → oddB j = true → ∃ d, b (j+1) + d = B * b j ∧ d < B
  pos : ∀ j, 0 < j → j ≤ t → 0 < b j

theorem nbeq_refl : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n+1 => nbeq_refl n

theorem nbeq_lt {j n : Nat} (h : j < n) : Nat.beq j n = false := nbeq_ne (Nat.ne_of_lt h)

theorem cv_top (B t N : Nat) : cv B (t+1) N (t+1) = N := by
  show (match Nat.beq (t+1) (t+1) with | true => N | false => cv B t (redN B t N) (t+1)) = N
  rw [nbeq_refl]

theorem cv_low (B t N : Nat) {j : Nat} (h : j ≤ t) : cv B (t+1) N j = cv B t (redN B t N) j := by
  show (match Nat.beq j (t+1) with | true => N | false => cv B t (redN B t N) j) = _
  rw [nbeq_lt (Nat.lt_succ_of_le h)]

theorem redN_spec (f t N : Nat) (h1 : (f+2)^(t+1) ≤ N) (h2 : N ≤ (f+2)^(t+2)) :
    (f+2)^t ≤ redN (f+2) (t+1) N ∧ redN (f+2) (t+1) N ≤ (f+2)^(t+1) ∧
    (oddB (t+1) = false → ∃ d, N = (f+2) * redN (f+2) (t+1) N + d ∧ d < f+2) ∧
    (oddB (t+1) = true → ∃ d, N + d = (f+2) * redN (f+2) (t+1) N ∧ d < f+2) := by
  have e1 : (f+2)^(t+1) = (f+2)^t * (f+2) := rfl
  have e2 : (f+2)^(t+2) = (f+2)^(t+1) * (f+2) := rfl
  rw [e1] at h1
  rw [e2] at h2
  show (f+2)^t ≤ (match oddB (t+1) with | true => (N + ((f+2) - 1)) / (f+2) | false => N / (f+2)) ∧
    (match oddB (t+1) with | true => (N + ((f+2) - 1)) / (f+2) | false => N / (f+2)) ≤ (f+2)^(t+1) ∧
    (oddB (t+1) = false → ∃ d, N = (f+2) * (match oddB (t+1) with
      | true => (N + ((f+2) - 1)) / (f+2) | false => N / (f+2)) + d ∧ d < f+2) ∧
    (oddB (t+1) = true → ∃ d, N + d = (f+2) * (match oddB (t+1) with
      | true => (N + ((f+2) - 1)) / (f+2) | false => N / (f+2)) ∧ d < f+2)
  generalize (f+2)^(t+1) = Y at h2 ⊢
  generalize (f+2)^t = X at h1 ⊢
  cases oddB (t+1) with
  | false =>
    show X ≤ N / (f+2) ∧ N / (f+2) ≤ Y ∧ (_ → ∃ d, N = (f+2) * (N / (f+2)) + d ∧ d < f+2) ∧ _
    obtain ⟨r, hr, e⟩ := DesignKit.div_spec N (n := f+2) (Nat.succ_pos _)
    generalize N / (f+2) = q at e ⊢
    refine ⟨?_, ?_, fun _ => ⟨r, e, hr⟩, fun h => Bool.noConfusion h⟩
    · cases Nat.lt_or_ge q X with
      | inr h => exact h
      | inl h =>
        have h3 : (f+2) * (q+1) ≤ (f+2) * X := Nat.mul_le_mul_left _ h
        exact False.elim (by lin [f, q, X, N, r] using h3, h1, e, hr)
    · cases Nat.lt_or_ge Y q with
      | inr h => exact h
      | inl h =>
        have h3 : (f+2) * (Y+1) ≤ (f+2) * q := Nat.mul_le_mul_left _ h
        exact False.elim (by lin [f, q, Y, N, r] using h3, h2, e.symm)
  | true =>
    show X ≤ (N + (f+1)) / (f+2) ∧ (N + (f+1)) / (f+2) ≤ Y ∧ _ ∧
      (_ → ∃ d, N + d = (f+2) * ((N + (f+1)) / (f+2)) ∧ d < f+2)
    obtain ⟨r, hr, e⟩ := DesignKit.div_spec (N + (f+1)) (n := f+2) (Nat.succ_pos _)
    generalize (N + (f+1)) / (f+2) = q at e ⊢
    obtain ⟨d, hd⟩ := Nat.le.dest (Nat.le_of_lt_succ hr)
    have e3 : N + d = (f+2) * q := by
      apply ZN.add_right_cancel (c := r)
      rw [← e, ← hd]
      nring [N, d, r]
    refine ⟨?_, ?_, fun h => Bool.noConfusion h, fun _ => ⟨d, e3, ?_⟩⟩
    · cases Nat.lt_or_ge q X with
      | inr h => exact h
      | inl h =>
        have h3 : (f+2) * (q+1) ≤ (f+2) * X := Nat.mul_le_mul_left _ h
        exact False.elim (by lin [f, q, X, N, d] using h3, h1, e3)
    · cases Nat.lt_or_ge Y q with
      | inr h => exact h
      | inl h =>
        have h3 : (f+2) * (Y+1) ≤ (f+2) * q := Nat.mul_le_mul_left _ h
        exact False.elim (by lin [f, q, Y, N, d, r] using h3, h2, e3.symm, hd)
    · lin [f, d, r] using hd

theorem pow_pos' {B : Nat} (hB : 0 < B) : ∀ t : Nat, 0 < B^t
  | 0 => Nat.succ_pos 0
  | t+1 => Nat.mul_pos (pow_pos' hB t) hB

theorem cv_ch (f : Nat) : ∀ t N, (f+2)^t ≤ N → N ≤ (f+2)^(t+1) → Ch (f+2) (t+1) N (cv (f+2) (t+1) N)
  | 0, N, h1, h2 => by
    have h2' : N ≤ 1 * (f+2) := h2
    rw [Nat.one_mul] at h2'
    refine ⟨rfl, cv_top _ _ _, ?_, ?_, ?_⟩
    · intro j hj _
      cases j with
      | zero => exact ⟨N, by rw [cv_top, cv_low _ _ _ (Nat.le_refl 0)]; show N = (f+2) * 0 + N; rw [Nat.mul_zero, Nat.zero_add], h2'⟩
      | succ j => exact absurd (Nat.lt_of_succ_lt_succ hj) (Nat.not_lt_zero j)
    · intro j hj ho
      cases j with
      | zero => exact Bool.noConfusion ho
      | succ j => exact absurd (Nat.lt_of_succ_lt_succ hj) (Nat.not_lt_zero j)
    · intro j h0 hj
      have e : j = 1 := Nat.le_antisymm hj h0
      subst e; rw [cv_top]; exact h1
  | t+1, N, h1, h2 => by
    obtain ⟨r1, r2, r3, r4⟩ := redN_spec f t N h1 h2
    have ih := cv_ch f t _ r1 r2
    have low : ∀ {j}, j ≤ t+1 → cv (f+2) (t+2) N j = cv (f+2) (t+1) (redN (f+2) (t+1) N) j :=
      fun h => cv_low _ _ _ h
    have hN : 0 < N := Nat.lt_of_lt_of_le (pow_pos' (Nat.succ_pos _) (t+1)) h1
    refine ⟨?_, cv_top _ _ _, ?_, ?_, ?_⟩
    · rw [low (Nat.zero_le _)]; exact ih.b0
    · intro j hj ho
      cases Nat.lt_or_ge j (t+1) with
      | inl h =>
        rw [low h, low (Nat.le_of_lt h)]; exact ih.ev j h ho
      | inr h =>
        have e : j = t+1 := Nat.le_antisymm (Nat.le_of_lt_succ hj) h
        subst e
        obtain ⟨d, e, hd⟩ := r3 ho
        exact ⟨d, by rw [cv_top, low (Nat.le_refl _), cv_top]; exact e, Nat.le_of_lt hd⟩
    · intro j hj ho
      cases Nat.lt_or_ge j (t+1) with
      | inl h =>
        rw [low h, low (Nat.le_of_lt h)]; exact ih.od j h ho
      | inr h =>
        have e : j = t+1 := Nat.le_antisymm (Nat.le_of_lt_succ hj) h
        subst e
        obtain ⟨d, e, hd⟩ := r4 ho
        exact ⟨d, by rw [cv_top, low (Nat.le_refl _), cv_top]; exact e, hd⟩
    · intro j h0 hj
      cases Nat.lt_or_ge j (t+2) with
      | inl h => rw [low (Nat.le_of_lt_succ h)]; exact ih.pos j h0 (Nat.le_of_lt_succ h)
      | inr h =>
        have e : j = t+2 := Nat.le_antisymm hj h
        subst e; rw [cv_top]; exact hN

section
variable {f t N : Nat} {b : Nat → Nat} (h : Ch (f+2) t N b)
include h

theorem Ch.lt_ev {j : Nat} (h0 : 0 < j) (hj : j < t) (ho : oddB j = false) : b j < b (j+1) := by
  obtain ⟨d, e, _⟩ := h.ev j hj ho
  obtain ⟨c, hc⟩ := Nat.le.dest (h.pos j h0 (Nat.le_of_lt hj))
  rw [e, ← hc]
  lin [f, c, d]

theorem Ch.le_succ {j : Nat} (h0 : 0 < j) (hj : j < t) : b j ≤ b (j+1) := by
  cases ho : oddB j with
  | false => exact Nat.le_of_lt (h.lt_ev h0 hj ho)
  | true =>
    obtain ⟨d, e, hd⟩ := h.od j hj ho
    obtain ⟨c, hc⟩ := Nat.le.dest (h.pos j h0 (Nat.le_of_lt hj))
    rw [← hc] at e ⊢
    generalize b (j+1) = y at e ⊢
    lin [f, c, d, y] using e.symm, hd

theorem Ch.lt_two {j : Nat} (h0 : 0 < j) (hj : j + 2 ≤ t) : b j < b (j+2) := by
  cases ho : oddB j with
  | false => exact Nat.lt_of_lt_of_le (h.lt_ev h0 (Nat.lt_of_succ_lt hj) ho) (h.le_succ (Nat.succ_pos _) hj)
  | true =>
    exact Nat.lt_of_le_of_lt (h.le_succ h0 (Nat.lt_of_succ_lt hj))
      (h.lt_ev (Nat.succ_pos _) hj (by show (!oddB j) = false; rw [ho]; rfl))

theorem Ch.mono {i : Nat} (h0 : 0 < i) : ∀ j, i ≤ j → j ≤ t → b i ≤ b j
  | 0, hij, _ => absurd (Nat.lt_of_lt_of_le h0 hij) (Nat.lt_irrefl 0)
  | j+1, hij, hj => by
    cases Nat.lt_or_ge i (j+1) with
    | inl hl =>
      have hl' := Nat.le_of_lt_succ hl
      exact Nat.le_trans (Ch.mono h0 j hl' (Nat.le_of_succ_le hj)) (h.le_succ (Nat.lt_of_lt_of_le h0 hl') hj)
    | inr hg => rw [Nat.le_antisymm hij hg]; exact Nat.le_refl _

theorem Ch.lt_far {i j : Nat} (h0 : 0 < i) (hij : i + 2 ≤ j) (hj : j ≤ t) : b i < b j :=
  Nat.lt_of_lt_of_le (h.lt_two h0 (Nat.le_trans hij hj)) (h.mono (Nat.succ_pos _) j hij hj)

theorem Ch.lt_top (hN : f + 2 < N) {j : Nat} (h0 : 0 < j) (hj : j < t) : b j < N := by
  cases Nat.lt_or_ge (j+1) t with
  | inl h2 => rw [← h.top]; exact h.lt_far h0 h2 (Nat.le_refl t)
  | inr h2 =>
    have e : j + 1 = t := Nat.le_antisymm hj h2
    have et : b (j+1) = N := by rw [e]; exact h.top
    cases ho : oddB j with
    | false => rw [← et]; exact h.lt_ev h0 hj ho
    | true =>
      obtain ⟨d, e1, hd⟩ := h.od j hj ho
      rw [et] at e1
      obtain ⟨c, hc⟩ := Nat.le.dest (h.pos j h0 (Nat.le_of_lt hj))
      rw [← hc] at e1 ⊢
      cases c with
      | zero => exact False.elim (by lin [f, d, N] using e1, hN)
      | succ c => lin [f, c, d, N] using e1.symm, hd

end

def digF (B N : Nat) : Nat → Nat → Nat
  | 0, t => t
  | k+1, t => match Nat.blt N (B^t) with
    | true => t
    | false => digF B N k (t+1)

def digits (B N : Nat) : Nat := digF B N N 0

theorem lt_pow {B : Nat} (hB : 2 ≤ B) : ∀ N : Nat, N < B^N
  | 0 => Nat.succ_pos 0
  | N+1 => by
    have ih := lt_pow hB N
    have h1 : B^N * 2 ≤ B^N * B := Nat.mul_le_mul_left _ hB
    show N+1 < B^N * B
    generalize B^N * B = y at h1 ⊢
    generalize B^N = x at ih h1
    lin [N, x, y] using ih, ih, h1

theorem digF_spec {B N : Nat} : ∀ k t : Nat, N < B^(t+k) → (∀ s, s < t → B^s ≤ N) →
    N < B^(digF B N k t) ∧ ∀ s, s < digF B N k t → B^s ≤ N
  | 0, t, h, hs => ⟨h, hs⟩
  | k+1, t, h, hs => by
    show N < B^(match Nat.blt N (B^t) with | true => t | false => digF B N k (t+1)) ∧
      ∀ s, s < (match Nat.blt N (B^t) with | true => t | false => digF B N k (t+1)) → B^s ≤ N
    cases hb : Nat.blt N (B^t) with
    | true => exact ⟨Nat.le_of_ble_eq_true hb, hs⟩
    | false =>
      have hge : B^t ≤ N := by
        cases Nat.lt_or_ge N (B^t) with
        | inr h => exact h
        | inl h =>
          have : Nat.blt N (B^t) = true := Nat.ble_eq_true_of_le h
          rw [this] at hb; exact Bool.noConfusion hb
      apply digF_spec k (t+1)
      · rw [Nat.succ_add]; exact h
      · intro s hs'
        cases Nat.lt_or_ge s t with
        | inl h => exact hs s h
        | inr h => rw [Nat.le_antisymm (Nat.le_of_lt_succ hs') h]; exact hge

theorem digits_lt {B : Nat} (hB : 2 ≤ B) (N : Nat) : N < B^(digits B N) :=
  (digF_spec N 0 (by rw [Nat.zero_add]; exact lt_pow hB N) (fun s hs => absurd hs (Nat.not_lt_zero s))).1

theorem digits_ge {B : Nat} (hB : 2 ≤ B) (N : Nat) {s : Nat} (hs : s < digits B N) : B^s ≤ N :=
  (digF_spec N 0 (by rw [Nat.zero_add]; exact lt_pow hB N) (fun s hs => absurd hs (Nat.not_lt_zero s))).2 s hs

theorem digits_le {B : Nat} (hB : 2 ≤ B) {N k : Nat} (h : N < B^k) : digits B N ≤ k := by
  cases Nat.lt_or_ge k (digits B N) with
  | inr h' => exact h'
  | inl h' => exact absurd (digits_ge hB N h') (Nat.not_le_of_lt h)

theorem pow_mono {B : Nat} (hB : 1 ≤ B) {s : Nat} : ∀ t : Nat, s ≤ t → B^s ≤ B^t
  | 0, h => by rw [Nat.le_antisymm h (Nat.zero_le _)]; exact Nat.le_refl _
  | t+1, h => by
    cases Nat.lt_or_ge s (t+1) with
    | inr h' => rw [Nat.le_antisymm h h']; exact Nat.le_refl _
    | inl h' =>
      have h1 := Nat.mul_le_mul_left (B^t) hB
      rw [Nat.mul_one] at h1
      exact Nat.le_trans (pow_mono hB t (Nat.le_of_lt_succ h')) h1

theorem digits_eq {B N t : Nat} (hB : 2 ≤ B) (h1 : B^t ≤ N) (h2 : N < B^(t+1)) : digits B N = t+1 := by
  apply Nat.le_antisymm (digits_le hB h2)
  cases Nat.lt_or_ge t (digits B N) with
  | inl h => exact h
  | inr h =>
    have h3 := pow_mono (Nat.le_of_succ_le hB) t h
    exact absurd (Nat.lt_of_lt_of_le (digits_lt hB N) h3) (Nat.not_lt_of_le h1)

theorem digits_succ {B N : Nat} (hB : 2 ≤ B) (hN : 1 ≤ N) : ∃ t, digits B N = t+1 ∧ B^t ≤ N ∧ N < B^(t+1) := by
  cases hd : digits B N with
  | zero =>
    have := digits_lt hB N
    rw [hd] at this
    exact absurd hN (Nat.not_le_of_lt this)
  | succ t =>
    refine ⟨t, rfl, digits_ge hB N (by rw [hd]; exact Nat.lt_succ_self t), ?_⟩
    have := digits_lt hB N
    rw [hd] at this; exact this

theorem chain_digits (f : Nat) {N : Nat} (hN : 1 ≤ N) :
    Ch (f+2) (digits (f+2) N) N (cv (f+2) (digits (f+2) N) N) := by
  obtain ⟨t, e, h1, h2⟩ := digits_succ (B := f+2) (Nat.le_add_left 2 f) hN
  rw [e]; exact cv_ch f t N h1 (Nat.le_of_lt h2)

end Radix
