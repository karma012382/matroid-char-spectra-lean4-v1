import LiftP.Types
import LiftP.Data.Extra
set_option genInjectivity false
set_option genCtorIdx false
namespace LiftP
open DesignKit

def cfgAt (k : Nat) : Cfg := (nthD dTD types k).C

def kindAt (k : Nat) : Kind := (nthD dTD types k).k

theorem kindAt_ok {k : Nat} (hk : k < 163) : kindOK (cfgAt k) (kindAt k) = true := by
  have h : k < types.length := by rw [types_len]; exact hk
  exact allOK_nth types_ok k h

theorem ltB {k n : Nat} (h : Nat.ble (k + 1) n = true) : k < n := Nat.le_of_ble_eq_true h

theorem memN_false {i : Nat} {l : List Nat} (h : ¬ i ∈ l) : memN i l = false := by
  cases hb : memN i l with
  | false => rfl
  | true => exact absurd (memN_mem hb) h

def bEq : Bool → Bool → Bool
  | true, b => b
  | false, b => !b

theorem bEq_eq : ∀ {a b : Bool}, bEq a b = true → a = b
  | true, true, _ => rfl
  | false, false, _ => rfl
  | true, false, h => Bool.noConfusion h
  | false, true, h => Bool.noConfusion h

def allNL (g : Nat → Bool) : List Nat → Bool
  | [] => true
  | x :: l => g x && allNL g l

theorem allNL_spec {g : Nat → Bool} : ∀ {l : List Nat}, allNL g l = true → ∀ x, x ∈ l → g x = true
  | [], _, x, hx => absurd hx (fun h => nomatch h)
  | y :: l, h, x, hx => by
    have h1 := andT h
    cases hx with
    | head => exact h1.1
    | tail _ hx' => exact allNL_spec h1.2 x hx'

def cntN (g : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => (match g n with | true => 1 | false => 0) + cntN g n

def L7 : List Nat := [32, 78, 91, 146, 147]
def L11 : List Nat := [7, 94, 95, 96, 123, 128, 150]
def L23 : List Nat := [0, 79, 80, 87, 90, 93, 104, 133]
def L37 : List Nat := [127]

theorem chk7 : allN (fun k => bEq ((kindAt k).failAt 7) (memN k L7)) 163 = true := by decide +kernel
theorem chk11 : allN (fun k => bEq ((kindAt k).failAt 11) (memN k L11)) 163 = true := by decide +kernel
theorem chk23 : allN (fun k => bEq ((kindAt k).failAt 23) (memN k L23)) 163 = true := by decide +kernel
theorem chk37 : allN (fun k => bEq ((kindAt k).failAt 37) (memN k L37)) 163 = true := by decide +kernel
theorem chk10 : allNL (fun k => Nat.beq (cfgAt k).n 10) (L7 ++ (L11 ++ (L23 ++ L37))) = true := by decide +kernel

theorem fail_iff {p : Nat} {L : List Nat}
    (hk : ∀ {k}, k < 163 → (FailsAt p (cfgAt k) ↔ (kindAt k).failAt p = true))
    (hc : allN (fun k => bEq ((kindAt k).failAt p) (memN k L)) 163 = true) :
    ∀ k, k < 163 → (FailsAt p (cfgAt k) ↔ k ∈ L) := by
  intro k hk'
  have e : (kindAt k).failAt p = memN k L := bEq_eq (allN_spec hc k hk')
  have h := hk hk'
  exact ⟨fun hf => memN_mem (e ▸ h.1 hf), fun hm => h.2 (e ▸ mem_memN hm)⟩

theorem axisA_lift (p : Nat) (hp : IsPrime p) (h7 : 7 ≤ p) (hX : ¬ p ∈ [7, 11, 23, 37]) :
    ∀ k, k < 163 → ∀ P, SRp p (cfgAt k) P → Lift2 p (cfgAt k) P :=
  fun _ hk => kind_lift_gen (kindAt_ok hk) hp h7 (memN_false hX)

theorem axisA_fail7 : ∀ k, k < 163 → (FailsAt 7 (cfgAt k) ↔ k ∈ L7) :=
  fail_iff (fun hk => kind_at7 (kindAt_ok hk)) chk7
theorem axisA_fail11 : ∀ k, k < 163 → (FailsAt 11 (cfgAt k) ↔ k ∈ L11) :=
  fail_iff (fun hk => kind_at11 (kindAt_ok hk)) chk11
theorem axisA_fail23 : ∀ k, k < 163 → (FailsAt 23 (cfgAt k) ↔ k ∈ L23) :=
  fail_iff (fun hk => kind_at23 (kindAt_ok hk)) chk23
theorem axisA_fail37 : ∀ k, k < 163 → (FailsAt 37 (cfgAt k) ↔ k ∈ L37) :=
  fail_iff (fun hk => kind_at37 (kindAt_ok hk)) chk37

theorem axisA_ten : ∀ k, k ∈ L7 ++ (L11 ++ (L23 ++ L37)) → (cfgAt k).n = 10 :=
  fun k hk => Nat.eq_of_beq_eq_true (allNL_spec chk10 k hk)

theorem axisA_main :
    (∀ p, IsPrime p → 7 ≤ p → ¬ p ∈ [7, 11, 23, 37] →
      ∀ k, k < 163 → ∀ P, SRp p (cfgAt k) P → Lift2 p (cfgAt k) P) ∧
    (∀ k, k < 163 → (FailsAt 7 (cfgAt k) ↔ k ∈ L7)) ∧
    (∀ k, k < 163 → (FailsAt 11 (cfgAt k) ↔ k ∈ L11)) ∧
    (∀ k, k < 163 → (FailsAt 23 (cfgAt k) ↔ k ∈ L23)) ∧
    (∀ k, k < 163 → (FailsAt 37 (cfgAt k) ↔ k ∈ L37)) ∧
    L7.length = 5 ∧ L11.length = 7 ∧ L23.length = 8 ∧ L37.length = 1 ∧
    (∀ k, k ∈ L7 ++ (L11 ++ (L23 ++ L37)) → (cfgAt k).n = 10) :=
  ⟨axisA_lift, axisA_fail7, axisA_fail11, axisA_fail23, axisA_fail37, rfl, rfl, rfl, rfl, axisA_ten⟩

theorem x4_cases {p : Nat} (h : memN p [7, 11, 23, 37] = true) : p = 7 ∨ p = 11 ∨ p = 23 ∨ p = 37 := by
  have h' : (Nat.beq p 7 || (Nat.beq p 11 || (Nat.beq p 23 || (Nat.beq p 37 || false)))) = true := h
  cases h7 : Nat.beq p 7 with
  | true => exact Or.inl (Nat.eq_of_beq_eq_true h7)
  | false =>
    rw [h7] at h'
    cases h11 : Nat.beq p 11 with
    | true => exact Or.inr (Or.inl (Nat.eq_of_beq_eq_true h11))
    | false =>
      rw [h11] at h'
      cases h23 : Nat.beq p 23 with
      | true => exact Or.inr (Or.inr (Or.inl (Nat.eq_of_beq_eq_true h23)))
      | false =>
        rw [h23] at h'
        cases h37 : Nat.beq p 37 with
        | true => exact Or.inr (Or.inr (Or.inr (Nat.eq_of_beq_eq_true h37)))
        | false => rw [h37] at h'; exact Bool.noConfusion h'

theorem fails7_ex : FailsAt 7 (cfgAt 32) := (axisA_fail7 32 (ltB rfl)).2 (memN_mem rfl)
theorem fails11_ex : FailsAt 11 (cfgAt 7) := (axisA_fail11 7 (ltB rfl)).2 (memN_mem rfl)
theorem fails23_ex : FailsAt 23 (cfgAt 0) := (axisA_fail23 0 (ltB rfl)).2 (memN_mem rfl)
theorem fails37_ex : FailsAt 37 (cfgAt 127) := (axisA_fail37 127 (ltB rfl)).2 (memN_mem rfl)

theorem axisA_boundary_list (p : Nat) (hp : IsPrime p) (h7 : 7 ≤ p) :
    (∃ k, k < 163 ∧ FailsAt p (cfgAt k)) ↔ p ∈ [7, 11, 23, 37] := by
  constructor
  · intro ⟨k, hk, hf⟩
    cases hb : memN p [7, 11, 23, 37] with
    | true => exact memN_mem hb
    | false => exact absurd hf (not_fails (kind_lift_gen (kindAt_ok hk) hp h7 hb))
  · intro hm
    cases x4_cases (mem_memN hm) with
    | inl e => exact e ▸ ⟨32, ltB rfl, fails7_ex⟩
    | inr h => cases h with
      | inl e => exact e ▸ ⟨7, ltB rfl, fails11_ex⟩
      | inr h => cases h with
        | inl e => exact e ▸ ⟨0, ltB rfl, fails23_ex⟩
        | inr e => exact e ▸ ⟨127, ltB rfl, fails37_ex⟩

theorem axisA_boundary_def (p : Nat) (hm : p ∈ [7, 11, 23, 37]) : ∃ C : Cfg, C.n = 10 ∧ FailsAt p C := by
  cases x4_cases (mem_memN hm) with
  | inl e => exact e ▸ ⟨cfgAt 32, rfl, fails7_ex⟩
  | inr h => cases h with
    | inl e => exact e ▸ ⟨cfgAt 7, rfl, fails11_ex⟩
    | inr h => cases h with
      | inl e => exact e ▸ ⟨cfgAt 0, rfl, fails23_ex⟩
      | inr e => exact e ▸ ⟨cfgAt 127, rfl, fails37_ex⟩

def Q44 (p : Nat) (C : Cfg) : Prop := Empty0 C ∧ ∃ P, SRp p C P

theorem p2pos : 0 < 2 := ltB rfl
theorem p3pos : 0 < 3 := ltB rfl
theorem p5pos : 0 < 5 := ltB rfl
theorem p7pos : 0 < 7 := ltB rfl

theorem emp_of {k : Nat} (hk : k < 163) (he : (kindAt k).isEmp = true) : Empty0 (cfgAt k) :=
  (kind_emp (kindAt_ok hk) he).1

theorem axisB_pairs :
    (Q44 2 (cfgAt 151) ∧ (cfgAt 151).n = 7) ∧
    (Q44 3 (cfgAt 161) ∧ (cfgAt 161).n = 9) ∧
    (Q44 3 (cfgAt 19) ∧ (cfgAt 19).n = 10) ∧
    (Q44 3 (cfgAt 21) ∧ (cfgAt 21).n = 10) ∧
    (Q44 5 (cfgAt 59) ∧ (cfgAt 59).n = 10) ∧
    (Q44 5 (cfgAt 77) ∧ (cfgAt 77).n = 10) ∧
    (Q44 5 (cfgAt 105) ∧ (cfgAt 105).n = 10) ∧
    (Q44 7 cP11 ∧ cP11.n = 11) :=
  ⟨⟨⟨emp_of (ltB rfl) rfl, ⟨_, srB_sound p2pos (srS1 : srB 2 (cfgAt 151) wS1 = true)⟩⟩, rfl⟩,
   ⟨⟨emp_of (ltB rfl) rfl, ⟨_, srB_sound p3pos (srS11 : srB 3 (cfgAt 161) wS11 = true)⟩⟩, rfl⟩,
   ⟨⟨emp_of (ltB rfl) rfl, ⟨_, srB_sound p3pos (srA19 : srB 3 (cfgAt 19) wA19 = true)⟩⟩, rfl⟩,
   ⟨⟨emp_of (ltB rfl) rfl, ⟨_, srB_sound p3pos (srA21 : srB 3 (cfgAt 21) wA21 = true)⟩⟩, rfl⟩,
   ⟨⟨emp_of (ltB rfl) rfl, ⟨_, srB_sound p5pos (srA59 : srB 5 (cfgAt 59) wA59 = true)⟩⟩, rfl⟩,
   ⟨⟨emp_of (ltB rfl) rfl, ⟨_, srB_sound p5pos (srA77 : srB 5 (cfgAt 77) wA77 = true)⟩⟩, rfl⟩,
   ⟨⟨emp_of (ltB rfl) rfl, ⟨_, srB_sound p5pos (srA105 : srB 5 (cfgAt 105) wA105 = true)⟩⟩, rfl⟩,
   ⟨⟨ECert.empty0 okP11, ⟨_, srB_sound p7pos srP11⟩⟩, rfl⟩⟩

theorem p11_only7 (p : Nat) (hp : IsPrime p) (h : p ≠ 7) : ∀ P, ¬ SRp p cP11 P := by
  have hm : memN p (flat eP11.fss) = false := by
    rw [fssP11]
    cases hb : Nat.beq p 7 with
    | false => show (Nat.beq p 7 || false) = false; rw [hb]; rfl
    | true => exact absurd (Nat.eq_of_beq_eq_true hb) h
  exact ECert.noSRp okP11 hp hm

def empList : List Nat := [3, 4, 5, 9, 17, 18, 19, 20, 21, 24, 25, 26, 33, 34, 37, 38, 40, 42, 45, 46, 47, 51,
  58, 59, 65, 67, 68, 69, 71, 73, 74, 77, 81, 86, 88, 97, 100, 105, 109, 114, 130, 132, 138, 143,
  151, 157, 159, 161]

theorem chkEmp : allN (fun k => bEq (kindAt k).isEmp (memN k empList)) 163 = true := by decide +kernel
theorem empList_len : empList.length = 48 := rfl
theorem cntEmp : cntN (fun k => (kindAt k).isEmp) 163 = 48 := by decide +kernel

theorem axisB_split :
    (∀ k, k < 163 → k ∈ empList → Empty0 (cfgAt k) ∧ ∀ p, IsPrime p → 7 ≤ p → ∀ P, ¬ SRp p (cfgAt k) P) ∧
    (∀ k, k < 163 → ¬ k ∈ empList → ∃ q, IsPrime q ∧ QAd q (cfgAt k)) ∧
    empList.length = 48 := by
  refine ⟨fun k hk hm => ?_, fun k hk hm => ?_, rfl⟩
  · have e : (kindAt k).isEmp = memN k empList := bEq_eq (allN_spec chkEmp k hk)
    exact kind_emp (kindAt_ok hk) (e ▸ mem_memN hm)
  · have e : (kindAt k).isEmp = memN k empList := bEq_eq (allN_spec chkEmp k hk)
    exact kind_qad (kindAt_ok hk) (e ▸ memN_false hm)

def QBridge : Prop := ∀ q C, IsPrime q → QAd q C → ¬ Empty0 C

def MinQ44 (p m : Nat) : Prop :=
  (∃ k, k < 163 ∧ (cfgAt k).n = m ∧ Q44 p (cfgAt k)) ∧ ∀ k, k < 163 → Q44 p (cfgAt k) → m ≤ (cfgAt k).n

theorem chkN7 : allN (fun k => Nat.ble 7 (cfgAt k).n) 163 = true := by decide +kernel
theorem chkLow3 : allN (fun k => Nat.ble 9 (cfgAt k).n || (!(kindAt k).isEmp || (kindAt k).noSRat 3)) 163 = true := by
  decide +kernel
theorem chkLow5 : allN (fun k => Nat.ble 10 (cfgAt k).n || (!(kindAt k).isEmp || (kindAt k).noSRat 5)) 163 = true := by
  decide +kernel

theorem axisB_min2 : MinQ44 2 7 :=
  ⟨⟨151, ltB rfl, rfl, axisB_pairs.1.1⟩,
   fun k hk _ => Nat.le_of_ble_eq_true (allN_spec chkN7 k hk)⟩

theorem low_gen {p m : Nat} (hp : IsPrime p) (hB : QBridge)
    (hc : allN (fun k => Nat.ble m (cfgAt k).n || (!(kindAt k).isEmp || (kindAt k).noSRat p)) 163 = true) :
    ∀ k, k < 163 → Q44 p (cfgAt k) → m ≤ (cfgAt k).n := by
  intro k hk ⟨hE, P, hP⟩
  have h := allN_spec hc k hk
  cases hb : Nat.ble m (cfgAt k).n with
  | true => exact Nat.le_of_ble_eq_true hb
  | false =>
    have h1 : (!(kindAt k).isEmp || (kindAt k).noSRat p) = true := by
      have h' : (Nat.ble m (cfgAt k).n || (!(kindAt k).isEmp || (kindAt k).noSRat p)) = true := h
      rw [hb] at h'; exact h'
    cases he : (kindAt k).isEmp with
    | false =>
      obtain ⟨q, hq, hQ⟩ := kind_qad (kindAt_ok hk) he
      exact absurd hE (hB q _ hq hQ)
    | true =>
      have h2 : (kindAt k).noSRat p = true := by rw [he] at h1; exact h1
      exact absurd hP (kind_noSR (kindAt_ok hk) hp h2 P)

theorem prime2 : IsPrime 2 := primeB_spec (by decide +kernel)
theorem prime3 : IsPrime 3 := primeB_spec (by decide +kernel)
theorem prime5 : IsPrime 5 := primeB_spec (by decide +kernel)

theorem axisB_min3 (hB : QBridge) : MinQ44 3 9 :=
  ⟨⟨161, ltB rfl, rfl, axisB_pairs.2.1.1⟩, low_gen prime3 hB chkLow3⟩

theorem axisB_min5 (hB : QBridge) : MinQ44 5 10 :=
  ⟨⟨59, ltB rfl, rfl, axisB_pairs.2.2.2.2.1.1⟩, low_gen prime5 hB chkLow5⟩

theorem axisB_none_ge7 (hB : QBridge) (p : Nat) (hp : IsPrime p) (h7 : 7 ≤ p) :
    ∀ k, k < 163 → ¬ Q44 p (cfgAt k) := by
  intro k hk ⟨hE, P, hP⟩
  cases he : (kindAt k).isEmp with
  | false =>
    obtain ⟨q, hq, hQ⟩ := kind_qad (kindAt_ok hk) he
    exact hB q _ hq hQ hE
  | true => exact (kind_emp (kindAt_ok hk) he).2 p hp h7 P hP

theorem axisB_main :
    MinQ44 2 7 ∧ (QBridge → MinQ44 3 9) ∧ (QBridge → MinQ44 5 10) ∧
    (QBridge → ∀ p, IsPrime p → 7 ≤ p → ∀ k, k < 163 → ¬ Q44 p (cfgAt k)) ∧
    (Q44 7 cP11 ∧ cP11.n = 11) :=
  ⟨axisB_min2, axisB_min3, axisB_min5, axisB_none_ge7, axisB_pairs.2.2.2.2.2.2.2⟩

end LiftP
