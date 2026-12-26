import Radix.Bounds
set_option genInjectivity false
set_option genCtorIdx false
namespace Radix
open LiftP DesignKit

def primeS (q s : Nat) : Bool :=
  Nat.ble 2 q && (Nat.blt q (s * s) && allN (fun d => Nat.ble d 1 || !Nat.beq (q % d) 0) s)

theorem primeS_spec {q s : Nat} (h : primeS q s = true) : IsPrime q := by
  have h1 := andT h
  have h2 := andT h1.2
  have hq2 : 2 ≤ q := Nat.le_of_ble_eq_true h1.1
  have hqs : q < s * s := bltT h2.1
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hq2

  have small : ∀ m c, 2 ≤ m → q = m * c → m * m ≤ q → False := by
    intro m c hm hc hmm
    have hms : m < s := by
      cases Nat.lt_or_ge m s with
      | inl h => exact h
      | inr h => exact absurd (Nat.lt_of_lt_of_le hqs (Nat.le_trans (Nat.mul_le_mul h h) hmm)) (Nat.lt_irrefl q)
    have h3 := allN_spec h2.2 m hms
    have h4 : q % m = 0 := mod_eq_of (q := c) (by rw [Nat.add_zero]; exact hc) (Nat.lt_of_lt_of_le (Nat.succ_pos 1) hm)
    have h5 : Nat.ble m 1 = false := bleF hm
    rw [h5, h4] at h3
    exact Bool.noConfusion h3
  refine ⟨hq2, fun d ⟨c, hc⟩ => ?_⟩
  cases Nat.lt_or_ge d 2 with
  | inl hd =>
    cases d with
    | zero => rw [hc, Nat.zero_mul] at hq0; exact absurd hq0 (Nat.lt_irrefl 0)
    | succ d =>
      cases d with
      | zero => exact .inl rfl
      | succ d => exact absurd hd (Nat.not_lt_of_le (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le d))))
  | inr hd =>
    cases Nat.lt_or_ge c 2 with
    | inl hc2 =>
      cases c with
      | zero => rw [hc, Nat.mul_zero] at hq0; exact absurd hq0 (Nat.lt_irrefl 0)
      | succ c =>
        cases c with
        | zero => exact .inr (by rw [hc, Nat.mul_one])
        | succ c => exact absurd hc2 (Nat.not_lt_of_le (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le c))))
    | inr hc2 =>
      exfalso
      cases Nat.lt_or_ge d c with
      | inl hdc => exact small d c hd hc (by rw [hc]; exact Nat.mul_le_mul_left d (Nat.le_of_lt hdc))
      | inr hcd => exact small c d hc2 (by rw [hc]; exact Nat.mul_comm d c) (by rw [hc, Nat.mul_comm d c]; exact Nat.mul_le_mul_left c hcd)

theorem prime_1000003 : IsPrime 1000003 := primeS_spec (s := 1001) (by decide +kernel)
theorem prime_m31 : IsPrime 2147483647 := primeS_spec (s := 46341) (by decide +kernel)

theorem ex_1000003 : Q44S 1000003 (cfg 1000003 4) ∧ (cfg 1000003 4).n = 24 ∧ bry 1000003 = 44 :=
  ⟨cfg_q44 prime_1000003 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl), by decide +kernel, by decide +kernel⟩

theorem ex_m31 : Q44S 2147483647 (cfg 2147483647 4) ∧ (cfg 2147483647 4).n = 30 ∧ bry 2147483647 = 68 :=
  ⟨cfg_q44 prime_m31 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl), by decide +kernel, by decide +kernel⟩

end Radix
