import SignP.Axis2
import SignP.Data.W2
import SignP.Data.W3
import SignP.Data.W5
import SignP.Data.W7
import SignP.Data.W11
import SignP.Data.W13
import SignP.Data.W17
import SignP.Data.W19
import SignP.Data.W23
import SignP.Data.W29
import SignP.Data.W31
import SignP.Data.W41
set_option genInjectivity false
set_option genCtorIdx false
namespace SignP
open LiftP DesignKit

theorem axis1 :
    (Witness 2 8 W2 ∧ Witness 3 9 W3 ∧ Witness 5 25 W5) ∧
    (Witness 7 7 W7 ∧ Witness 11 11 W11) ∧
    (Witness 13 13 W13 ∧ Witness 17 17 W17 ∧ Witness 19 19 W19 ∧ Witness 23 23 W23 ∧
      Witness 29 29 W29 ∧ Witness 31 31 W31 ∧ Witness 41 41 W41) :=
  ⟨⟨W2_main, W3_main, W5_main⟩, ⟨W7_main, W11_main⟩,
    W13_main, W17_main, W19_main, W23_main, W29_main, W31_main, W41_main⟩

theorem axis2 {p : Nat} (hp : IsPrime p) : ∃ k, Witness p (p ^ (2 ^ k)) (Mp p hp) := by
  obtain ⟨k, h⟩ := Mp_finite hp
  exact ⟨k, Mp_simple hp, Mp_orient hp, h⟩

theorem char_exact {p : Nat} (hp : IsPrime p) {K : Type} (F : DField K) (h : F.ofInt p = F.zero) (m : Int) :
    F.ofInt m = F.zero ↔ ∃ z : Int, m = p * z := by
  have up : ∀ {a : Int}, Cg p a 0 → F.ofInt a = F.zero := by
    intro a ha
    obtain ⟨z, hz⟩ := ha
    have e : a = p * z := by rw [← hz]; exact ring2 a a (fun a _ => a) (fun a _ => a - 0) rfl
    rw [e, F.ofInt_mul, h, F.toCR.zero_mul]
  constructor
  · intro hm
    cases hd : dvdB p m with
    | true =>
      obtain ⟨z, hz⟩ := dvdB_true (ppos hp) hd
      exact ⟨z, by rw [← hz]; exact ring2 m m (fun a _ => a) (fun a _ => a - 0) rfl⟩
    | false =>
      obtain ⟨b, hb⟩ := resP_inv hp m (dvdB_false (ppos hp) hd)
      have e := up hb
      have e1 : F.ofInt (m * b - 1) = F.add (F.ofInt (m * b)) (F.ofInt (-1)) := F.ofInt_add _ _
      rw [e1, F.ofInt_mul, hm, F.toCR.zero_mul, F.toCR.ofInt_neg, F.ofInt_one] at e
      have e2 : F.one = F.zero := by
        rw [← F.toCR.neg_neg F.one, ← F.toCR.neg_zero, ← e, F.toCR.zero_add]
      exact absurd e2 F.one_ne
  · intro ⟨z, hz⟩
    rw [hz, F.ofInt_mul, h, F.toCR.zero_mul]

theorem axis2_prime {p : Nat} (hp : IsPrime p) (hN : C2 (Np p) + C3 (Np p) < p) : Witness p p (Mp p hp) :=
  ⟨Mp_simple hp, Mp_orient hp, fun _ F h => Mp_force hp F h, _, Zp p hp, Zp_card hp, Zp_char hp, Mp_prime hp hN⟩

theorem axis2_large {p : Nat} (hp : IsPrime p) (h : 2 ^ 28 ≤ p) : Witness p p (Mp p hp) :=
  ⟨Mp_simple hp, Mp_orient hp, fun _ F h => Mp_force hp F h, _, Zp p hp, Zp_card hp, Zp_char hp, Mp_large hp h⟩

theorem size_Mp {p : Nat} (hp : IsPrime p) :
    (p = 2 → Np p = 29) ∧ (p ≠ 2 → Np p + 10 = 13 + 10 * (lg p + pc p)) ∧ Np p ≤ 20 * lg p + 13 ∧
      (2 ^ lg p ≤ p ∧ p < 2 ^ (lg p + 1)) :=
  ⟨fun e => by rw [e]; exact Np_two, Np_odd hp.1, Np_le hp.1, lg_spec (ppos hp)⟩

theorem mul_as (a b : Nat) : ∀ c, a * b * c = a * (b * c)
  | 0 => rfl
  | c+1 => by
    show a * b * c + a * b = a * (b * c + b)
    rw [Nat.mul_add, mul_as a b c]
theorem C3_closed : ∀ n, 6 * C3 (n+2) = (n+2) * (n+1) * n
  | 0 => rfl
  | n+1 => by
    have h2 : 6 * C2 (n+2) = 3 * ((n+2) * (n+1)) := by
      rw [← C2_closed (n+1), ← mul_as]
    show 6 * (C2 (n+2) + C3 (n+2)) = (n+3) * (n+2) * (n+1)
    rw [Nat.mul_add, h2, C3_closed n, Nat.mul_comm 3, ← Nat.mul_add, Nat.add_comm 3 n, Nat.mul_comm ((n+2) * (n+1)) (n+3),
      mul_as (n+3)]

theorem binom_closed (n : Nat) : 2 * C2 (n+1) = (n+1) * n ∧ 6 * C3 (n+2) = (n+2) * (n+1) * n := ⟨C2_closed n, C3_closed n⟩

theorem prime_sq {p s : Nat} (h2 : 2 ≤ p) (hs : p < s * s) (h : trialB p s = true) : IsPrime p := by
  refine ⟨h2, fun d hd => ?_⟩
  have hp : 0 < p := Nat.lt_of_lt_of_le (Nat.succ_pos 1) h2
  have key : ∀ a b, p = a * b → 2 ≤ a → a < s → False := by
    intro a b e h2a hl
    refine trialB_spec h a h2a hl ?_
    have ha : 0 < a := Nat.lt_of_lt_of_le (Nat.succ_pos 1) h2a
    have h1 : Cg a (p : Int) 0 := ⟨(b : Int), by rw [zsub0, e]; rfl⟩
    exact cg_eq (Nat.mod_lt p ha) ha (Cg.trans (cg_mod a p) h1)
  obtain ⟨c, hc⟩ := hd
  cases Nat.lt_or_ge d 2 with
  | inl h' => cases d with
    | zero => rw [Nat.zero_mul] at hc; exact absurd hp (by rw [hc]; exact Nat.lt_irrefl 0)
    | succ d => cases d with
      | zero => exact Or.inl rfl
      | succ d => exact absurd h' (Nat.not_lt_of_le (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le d))))
  | inr h' => cases Nat.lt_or_ge c 2 with
    | inl hc' => cases c with
      | zero => rw [Nat.mul_zero] at hc; exact absurd hp (by rw [hc]; exact Nat.lt_irrefl 0)
      | succ c => cases c with
        | zero => rw [Nat.mul_one] at hc; exact Or.inr hc.symm
        | succ c => exact absurd hc' (Nat.not_lt_of_le (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le c))))
    | inr hc' => cases Nat.lt_or_ge d s with
      | inl hl => exact (key d c hc h' hl).elim
      | inr hl => cases Nat.lt_or_ge c s with
        | inl hl' => exact (key c d (by rw [Nat.mul_comm]; exact hc) hc' hl').elim
        | inr hl' => exact absurd hs (Nat.not_lt_of_le (by rw [hc]; exact Nat.mul_le_mul hl hl'))

set_option maxRecDepth 1000000 in
theorem pA : IsPrime 2752513 := prime_sq (s := 1660) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by decide +kernel)
set_option maxRecDepth 1000000 in
theorem pM : IsPrime 2147483647 := prime_sq (s := 46341) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by decide +kernel)

theorem lg_rec {k b : Nat} (hk : 1 ≤ k) (hb : b < 2) : lg (2 * k + b) = lg k + 1 := by
  have h2 : 2 ≤ 2 * k + b := Nat.le_trans (Nat.mul_le_mul_left 2 hk) (Nat.le_add_right _ _)
  obtain ⟨e1, _⟩ := hf_uniq (m := 2 * k + b) rfl hb
  unfold lg
  generalize hm : 2 * k + b = m at *
  cases m with
  | zero => exact absurd h2 (Nat.not_succ_le_zero _)
  | succ f =>
    show (bif Nat.ble (f+1) 1 then 0 else lgF f (hf (f+1)) + 1) = lgF k k + 1
    have hn : Nat.ble (f+1) 1 = false := by
      cases hc : Nat.ble (f+1) 1 with
      | false => rfl
      | true => exact absurd (Nat.le_of_ble_eq_true hc) (Nat.not_le_of_lt h2)
    rw [hn, e1]
    show lgF f k + 1 = lgF k k + 1
    rw [lgF_fuel (by rw [← e1]; exact hf_fuel (Nat.le_refl _) h2) (Nat.le_refl k)]

theorem pc_def : (pc 1 = 1 ∧ ∀ k b, 1 ≤ k → b < 2 → pc (2 * k + b) = pc k + b) ∧
    (lg 1 = 0 ∧ ∀ k b, 1 ≤ k → b < 2 → lg (2 * k + b) = lg k + 1) :=
  ⟨⟨rfl, fun _ _ hk hb => pc_rec hk hb⟩, rfl, fun _ _ hk hb => lg_rec hk hb⟩

def bv : List Bool → Nat → Nat
  | [], a => a
  | b :: l, a => bv l (2 * a + cond b 1 0)
def ones : List Bool → Nat
  | [] => 0
  | b :: l => ones l + cond b 1 0
theorem bv_spec : ∀ (l : List Bool) (a : Nat), 1 ≤ a → lg (bv l a) = lg a + l.length ∧ pc (bv l a) = pc a + ones l
  | [], _, _ => ⟨rfl, rfl⟩
  | b :: l, a, h => by
    have hb : cond b 1 0 < 2 := by cases b <;> decide
    have h1 : 1 ≤ 2 * a + cond b 1 0 :=
      Nat.le_trans h (Nat.le_trans (Nat.le_mul_of_pos_left a (Nat.succ_pos 1)) (Nat.le_add_right _ _))
    have ih := bv_spec l (2 * a + cond b 1 0) h1
    refine ⟨?_, ?_⟩
    · show lg (bv l (2 * a + cond b 1 0)) = lg a + (l.length + 1)
      rw [ih.1, lg_rec h hb, Nat.add_right_comm]; rfl
    · show pc (bv l (2 * a + cond b 1 0)) = pc a + (ones l + cond b 1 0)
      rw [ih.2, pc_rec h hb, Nat.add_right_comm, Nat.add_assoc]

theorem Np_bits {p n : Nat} (l : List Bool) (h : p = bv l 1) (h2 : 2 ≤ p) (h3 : p ≠ 2)
    (hn : n + 10 = 13 + 10 * (l.length + (1 + ones l))) : Np p = n := by
  have e := Np_odd h2 h3
  have s := bv_spec l 1 (Nat.le_refl 1)
  have h0 : lg 1 = 0 := rfl
  rw [← h, h0, Nat.zero_add] at s
  have h1 : pc 1 = 1 := rfl
  rw [s.1, s.2, h1, ← hn] at e
  exact Nat.le_antisymm (le_of_add10 (Nat.le_of_eq e)) (le_of_add10 (Nat.le_of_eq e.symm))

theorem NpA : Np 2752513 = 253 :=
  Np_bits [false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, true] rfl (Nat.le_of_ble_eq_true rfl) (fun h => Bool.noConfusion (congrArg (Nat.beq 2) h)) rfl
theorem NpM : Np 2147483647 = 613 :=
  Np_bits [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true] rfl (Nat.le_of_ble_eq_true rfl)
    (fun h => Bool.noConfusion (congrArg (Nat.beq 2) h)) rfl
set_option maxRecDepth 100000 in
theorem cntA : C2 253 + C3 253 = 2699004 := by decide +kernel

theorem ex_2752513 : Np 2752513 = 253 ∧ C2 253 + C3 253 = 2699004 ∧ Witness 2752513 2752513 (Mp 2752513 pA) :=
  ⟨NpA, cntA, axis2_prime pA (by rw [NpA, cntA]; exact Nat.le_of_ble_eq_true rfl)⟩

theorem ex_m31 : Np 2147483647 = 613 ∧ Witness 2147483647 2147483647 (Mp 2147483647 pM) :=
  ⟨NpM, axis2_large pM (Nat.le_of_ble_eq_true rfl)⟩

theorem every_prime {p : Nat} (hp : IsPrime p) :
    ∃ (n : Nat) (M : Mat3 n), Simple M ∧ Orientable M ∧
      (∀ (K : Type) (F : DField K), RepOver F M → F.ofInt p = F.zero) ∧
      ∃ (K : Type) (F : DField K), RepOver F M := by
  obtain ⟨k, hs, ho, h1, K, F, _, _, h2⟩ := axis2 hp
  exact ⟨Np p, Mp p hp, hs, ho, h1, K, F, h2⟩

end SignP
