import Radix.Examples
set_option genInjectivity false
set_option genCtorIdx false
namespace Radix
open LiftP DesignKit

theorem main_axis1 :
    (∀ x, x ∈ wits → Wit x.1 x.2 (n22 x.1)) ∧
    fsts wits = [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97] ∧
    (∀ p, IsPrime p → 7 ≤ p → p < 100 → ∃ C, Wit p C (n22 p)) ∧
    cW7 = cP11 :=
  ⟨axis1_all, wits_primes, fun _ hp h7 h100 => axis1 hp h7 h100, cW7_eq⟩

theorem main_axis2 : ∀ p B, IsPrime p → 2 ≤ B → B + 2 ≤ p →
    Q44S p (cfg p B) ∧
    (∃ k, (cfg p B).n = 2 * B + 7 + k ∧ B^k ≤ p ∧ p < B^(k+1)) ∧
    SRp p (cfg p B) (ptN p B) ∧
    (∀ i j k, Tri (cfg p B) i j k →
      (OnLine (cfg p B) i j k ↔ (p : Int) ∣ det3Z (ptN p B i) (ptN p B j) (ptN p B k))) ∧
    (∀ (K : Type) (F : DField K), (∃ P, SRK F (cfg p B) P) ↔ F.ofInt (p : Int) = F.zero) ∧
    (∀ l, IsPrime l → (∃ P, SRp l (cfg p B) P) → l = p) :=
  fun _ _ hp hB hBp => ⟨cfg_q44 hp hB hBp, cfg_count hB (Nat.le_of_succ_le hp.1), cfg_SRp hp hB hBp,
    fun _ _ _ hT => cfg_onLine hp hB hBp hT, fun _ F => cfg_real_iff hp hB hBp F,
    fun _ hl ⟨_, h⟩ => cfg_only hp hB hBp hl h⟩

theorem main_boundary : ∀ p B, IsPrime p → 2 ≤ B →
    ((Simple (cfg p B) ∧ SRp p (cfg p B) (ptN p B)) ↔ B + 2 ≤ p) ∧
    (Distinct p (cfg p B).n (ptN p B) ↔ B + 2 ≤ p) :=
  fun _ _ hp hB => ⟨cfg_boundary hp hB, cfg_distinct_iff hp hB⟩

theorem main_bounds :
    (∀ p, IsPrime p → p ≠ 5 → ∃ C, Q44S p C ∧ C.n < bry p) ∧
    (∀ p, IsPrime p → MLe p (bry p)) ∧
    (∀ p B k, IsPrime p → 2 ≤ B → B + 2 ≤ p → p ≤ B^k → MLe p (2 * B + 6 + k)) ∧
    (∀ p B s, IsPrime p → 2 ≤ B → B + 2 ≤ p → p ≤ B^(s*B) → MLe p ((s + 2) * B + 6)) ∧
    (∀ p, IsPrime p → 5 ≤ p → ∃ C, Q44S p C ∧ C.n * lg2 (lg2 p) ≤ 8 * lg2 p) ∧
    (∀ r p, IsPrime p → 5 ≤ p → 2^(2^(8*r)) ≤ p → ∃ C, Q44S p C ∧ r * C.n ≤ lg2 p) ∧
    (∀ p m, IsPrime p → p ≠ 5 → IsM p m → m < bry p) ∧
    (Q44S 1000003 (cfg 1000003 4) ∧ (cfg 1000003 4).n = 24 ∧ bry 1000003 = 44) ∧
    (Q44S 2147483647 (cfg 2147483647 4) ∧ (cfg 2147483647 4).n = 30 ∧ bry 2147483647 = 68) :=
  ⟨fun _ hp h5 => beats hp h5, fun _ hp => mle_bry hp,
   fun _ _ _ hp hB hBp h => mle_of_pow hp hB hBp h, fun _ _ _ hp hB hBp h => mle_self_pow hp hB hBp h,
   fun _ hp h5 => loglog hp h5, fun r _ hp h5 h => below_linear r hp h h5,
   fun _ _ hp h5 hm => min_lt_bry hp h5 hm, ex_1000003, ex_m31⟩

theorem mainPair :
    ((∀ x, x ∈ wits → Wit x.1 x.2 (n22 x.1)) ∧
      fsts wits = [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97] ∧
      (∀ p, IsPrime p → 7 ≤ p → p < 100 → ∃ C, Wit p C (n22 p)) ∧ cW7 = cP11) ∧
    (∀ p B, IsPrime p → 2 ≤ B → B + 2 ≤ p → Q44S p (cfg p B) ∧
      (∃ k, (cfg p B).n = 2 * B + 7 + k ∧ B^k ≤ p ∧ p < B^(k+1))) ∧
    (∀ p, IsPrime p → p ≠ 5 → ∃ C, Q44S p C ∧ C.n < bry p) ∧
    (∀ p, IsPrime p → 5 ≤ p → ∃ C, Q44S p C ∧ C.n * lg2 (lg2 p) ≤ 8 * lg2 p) :=
  ⟨main_axis1, fun p B hp hB hBp => ⟨(main_axis2 p B hp hB hBp).1, (main_axis2 p B hp hB hBp).2.1⟩,
   main_bounds.1, main_bounds.2.2.2.2.1⟩

end Radix
