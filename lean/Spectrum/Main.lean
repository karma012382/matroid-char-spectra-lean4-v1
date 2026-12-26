import Spectrum.WordN
import Spectrum.Char
import SignP.Ext
set_option genInjectivity false
set_option genCtorIdx false
namespace Spectrum
open SignP LiftP DesignKit

def MN (N : Nat) (h : 0 < N) : Mat3 (Nn true N) := MP (prE true (wordN N)) (prE_idx true (wordN_wf h)) (prE_G true _)

def MC (N : Nat) (h : 0 < N) : Mat3 (Nn false N) := MP (prE false (wordN N)) (prE_idx false (wordN_wf h)) (prE_G false _)

section
variable {N : Nat} (h : 0 < N)

theorem MN_simple : Simple (MN N h) := MP_simple _ _ _
theorem MN_orient : Orientable (MN N h) := MP_orient _ _ _
theorem MC_simple : Simple (MC N h) := MP_simple _ _ _
theorem MC_orient : Orientable (MC N h) := MP_orient _ _ _

theorem MN_force {K : Type} (F : DField K) (hr : RepOver F (MN N h)) : F.ofInt (N : Int) = F.zero := by
  have e := forceT F (wordN_wf h) hr
  rw [(wordN_ws h).last] at e; exact e

theorem MC_force {K : Type} (F : DField K) (hr : RepOver F (MC N h)) : F.ofInt (N : Int) ≠ F.zero := by
  have e := forceF F (wordN_wf h) hr
  rw [(wordN_ws h).last] at e; exact e

theorem MN_rep {K : Type} (F : DField K) (h0 : F.ofInt (N : Int) = F.zero) {m : Nat} (hm : AtLeast K m)
    (hN : C2 (Nn true N) + C3 (Nn true N) < m) : RepOver F (MN N h) :=
  MP_rep _ _ _ F (prE_val F.toCR true (fun _ => by rw [(wordN_ws h).last]; exact h0))
    (prE_gen F.toCR true (wordN_wf h) F.one_ne (fun e => Bool.noConfusion e)) hm hN

theorem MC_rep {K : Type} (F : DField K) (h0 : F.ofInt (N : Int) ≠ F.zero) {m : Nat} (hm : AtLeast K m)
    (hN : C2 (Nn false N) + C3 (Nn false N) < m) : RepOver F (MC N h) :=
  MP_rep _ _ _ F (prE_val F.toCR false (fun e => Bool.noConfusion e))
    (prE_gen F.toCR false (wordN_wf h) F.one_ne (fun _ => by rw [(wordN_ws h).last]; exact h0)) hm hN

theorem MN_iff {K : Type} (F : DField K) {m : Nat} (hm : AtLeast K m) (hN : C2 (Nn true N) + C3 (Nn true N) < m) :
    RepOver F (MN N h) ↔ F.ofInt (N : Int) = F.zero := ⟨MN_force h F, fun h0 => MN_rep h F h0 hm hN⟩
theorem MC_iff {K : Type} (F : DField K) {m : Nat} (hm : AtLeast K m) (hN : C2 (Nn false N) + C3 (Nn false N) < m) :
    RepOver F (MC N h) ↔ F.ofInt (N : Int) ≠ F.zero := ⟨MC_force h F, fun h0 => MC_rep h F h0 hm hN⟩

theorem MN_finite {p : Nat} (hp : IsPrime p) (hd : p ∣ N) : ∃ (k : Nat) (K : Type) (F : DField K),
    HasCard K (p ^ (2 ^ k)) ∧ HasChar F p ∧ RepOver F (MN N h) := by
  obtain ⟨k, K, F, hk, hc, h0⟩ := exists_big hp (C2 (Nn true N) + C3 (Nn true N))
  refine ⟨k, K, F, hc, hasChar_of F hp h0, MN_rep h F ?_ (hc.atLeast (Nat.le_refl _)) hk⟩
  obtain ⟨z, hz⟩ := z_of_dvd hd
  rw [hz]; exact ofInt_mulz F h0 z

theorem MN_prime {p : Nat} (hp : IsPrime p) (hd : p ∣ N) (hN : C2 (Nn true N) + C3 (Nn true N) < p) :
    RepOver (Zp p hp) (MN N h) := by
  refine MN_rep h _ ?_ ((Zp_card hp).atLeast (Nat.le_refl _)) hN
  obtain ⟨z, hz⟩ := z_of_dvd hd
  rw [hz]; exact ofInt_mulz _ (Zp_char hp) z

theorem MN_char (c : Nat) : CharIn (MN N h) c ↔ IsPrime c ∧ c ∣ N := by
  constructor
  · intro ⟨K, F, hc, hr⟩
    have hd := dvd_of_z ((hc N).1 (MN_force h F hr))
    refine ⟨hasChar_prime F hc (fun e => ?_), hd⟩
    obtain ⟨k, hk⟩ := hd
    rw [e, Nat.zero_mul] at hk
    exact absurd h (by rw [hk]; exact Nat.lt_irrefl 0)
  · intro ⟨hp, hd⟩
    obtain ⟨_, K, F, _, hc, hr⟩ := MN_finite h hp hd
    exact ⟨K, F, hc, hr⟩

theorem MC_char0 {K : Type} (F : DField K) (hc : HasChar F 0) : RepOver F (MC N h) := by
  refine MC_rep h F (fun e => ?_) (char0_atLeast F hc _) (Nat.lt_succ_self _)
  obtain ⟨z, hz⟩ := (hc N).1 e
  have hz0 : ((0 : Nat) : Int) * z = 0 := zzero_mul z
  have e1 : (N : Int) = ((0 : Nat) : Int) := hz.trans hz0
  exact absurd h (by rw [Int.ofNat.inj e1]; exact Nat.lt_irrefl 0)

theorem MC_char (c : Nat) (hc0 : c ≠ 0) : CharIn (MC N h) c ↔ IsPrime c ∧ ¬ c ∣ N := by
  constructor
  · intro ⟨K, F, hc, hr⟩
    refine ⟨hasChar_prime F hc hc0, fun hd => MC_force h F hr ?_⟩
    exact (hc N).2 (z_of_dvd hd)
  · intro ⟨hp, hd⟩
    obtain ⟨k, K, F, hk, hq, h0⟩ := exists_big hp (C2 (Nn false N) + C3 (Nn false N))
    have hc := hasChar_of F hp h0
    exact ⟨K, F, hc, MC_rep h F (fun e => hd (dvd_of_z ((hc N).1 e))) (hq.atLeast (Nat.le_refl _)) hk⟩

end

theorem q52 (P : List Nat) (hP : ∀ p, p ∈ P → IsPrime p) :
    ∃ (n : Nat) (M : Mat3 n), Simple M ∧ Orientable M ∧ CharSet M P ∧
      (∀ p, p ∈ P → ∃ (k : Nat) (K : Type) (F : DField K), HasCard K (p ^ (2 ^ k)) ∧ HasChar F p ∧ RepOver F M) ∧
      n = 16 * lg (prodL P) + 10 * pc (prodL P) + 3 := by
  have h := prodL_pos hP
  refine ⟨_, MN (prodL P) h, MN_simple h, MN_orient h, fun c => ?_, fun p hp => ?_, Nn_eq true h⟩
  · constructor
    · intro hc
      have := (MN_char h c).1 hc
      exact (dvd_prodL this.1 hP).1 this.2
    · intro hc
      exact (MN_char h c).2 ⟨hP c hc, (dvd_prodL (hP c hc) hP).2 hc⟩
  · exact MN_finite h (hP p hp) ((dvd_prodL (hP p hp) hP).2 hp)

theorem q52_empty : ∃ M : Mat3 13, Simple M ∧ Orientable M ∧ ∀ (K : Type) (F : DField K), ¬ RepOver F M :=
  ⟨MN 1 (Nat.succ_pos 0), MN_simple _, MN_orient _, fun _ F h => F.one_ne (F.ofInt_one.symm.trans (MN_force _ F h))⟩

theorem cofinite (P : List Nat) (hP : ∀ p, p ∈ P → IsPrime p) :
    ∃ (n : Nat) (M : Mat3 n), Simple M ∧ Orientable M ∧
      (∀ (K : Type) (F : DField K), HasChar F 0 → RepOver F M) ∧
      ∀ c, c ≠ 0 → (CharIn M c ↔ IsPrime c ∧ ¬ c ∈ P) := by
  have h := prodL_pos hP
  refine ⟨_, MC (prodL P) h, MC_simple h, MC_orient h, fun _ F hc => MC_char0 h F hc, fun c hc => ?_⟩
  refine Iff.trans (MC_char h c hc) ⟨fun ⟨a, b⟩ => ⟨a, fun m => b ((dvd_prodL a hP).2 m)⟩, fun ⟨a, b⟩ => ⟨a, fun m => b ((dvd_prodL a hP).1 m)⟩⟩

theorem pair_prime {a b : Nat} (ha : IsPrime a) (hb : IsPrime b) : ∀ p, p ∈ [a, b] → IsPrime p := fun p hp => by
  cases hp with
  | head => exact ha
  | tail _ hp => cases hp with
    | head => exact hb
    | tail _ hp => exact nomatch hp
theorem mem2 {a b c : Nat} : c ∈ [a, b] ↔ c = a ∨ c = b := by
  constructor
  · intro h
    cases h with
    | head => exact Or.inl rfl
    | tail _ h => cases h with
      | head => exact Or.inr rfl
      | tail _ h => exact nomatch h
  · intro h
    cases h with
    | inl e => rw [e]; exact List.Mem.head _
    | inr e => rw [e]; exact List.Mem.tail _ (List.Mem.head _)

theorem rep_at {N p : Nat} (h : 0 < N) (hp : IsPrime p) (hd : p ∣ N) (k : Nat)
    (hN : C2 (Nn true N) + C3 (Nn true N) < p ^ (2 ^ k)) :
    ∃ (K : Type) (F : DField K), HasCard K (p ^ (2 ^ k)) ∧ HasChar F p ∧ RepOver F (MN N h) := by
  obtain ⟨K, F, hc, h0⟩ := tower hp k
  refine ⟨K, F, hc, hasChar_of F hp h0, MN_rep h F ?_ (hc.atLeast (Nat.le_refl _)) hN⟩
  obtain ⟨z, hz⟩ := z_of_dvd hd
  rw [hz]; exact ofInt_mulz F h0 z

theorem ex6 : ∃ M : Mat3 55, Simple M ∧ Orientable M ∧ (∀ c, CharIn M c ↔ c = 2 ∨ c = 3) ∧
    (∃ (K : Type) (F : DField K), HasCard K (2 ^ 16) ∧ HasChar F 2 ∧ RepOver F M) ∧
    (∃ (K : Type) (F : DField K), HasCard K (3 ^ 16) ∧ HasChar F 3 ∧ RepOver F M) :=
  ⟨MN 6 (Nat.succ_pos 5), MN_simple _, MN_orient _,
    fun c => Iff.trans (MN_char _ c) (Iff.trans
      ⟨fun ⟨a, b⟩ => (dvd_prodL a (pair_prime p2 p3)).1 b,
       fun m => ⟨pair_prime p2 p3 c m, (dvd_prodL (pair_prime p2 p3 c m) (pair_prime p2 p3)).2 m⟩⟩ mem2),
    rep_at _ p2 ⟨3, rfl⟩ 4 (Nat.le_of_ble_eq_true (by decide +kernel)),
    rep_at _ p3 ⟨2, rfl⟩ 4 (Nat.le_of_ble_eq_true (by decide +kernel))⟩

theorem ex15 : ∃ M : Mat3 91, Simple M ∧ Orientable M ∧ (∀ c, CharIn M c ↔ c = 3 ∨ c = 5) ∧
    (∃ (K : Type) (F : DField K), HasCard K (3 ^ 16) ∧ HasChar F 3 ∧ RepOver F M) ∧
    (∃ (K : Type) (F : DField K), HasCard K (5 ^ 8) ∧ HasChar F 5 ∧ RepOver F M) :=
  ⟨MN 15 (Nat.succ_pos 14), MN_simple _, MN_orient _,
    fun c => Iff.trans (MN_char _ c) (Iff.trans
      ⟨fun ⟨a, b⟩ => (dvd_prodL a (pair_prime p3 p5)).1 b,
       fun m => ⟨pair_prime p3 p5 c m, (dvd_prodL (pair_prime p3 p5 c m) (pair_prime p3 p5)).2 m⟩⟩ mem2),
    rep_at _ p3 ⟨5, rfl⟩ 4 (Nat.le_of_ble_eq_true (by decide +kernel)),
    rep_at _ p5 ⟨3, rfl⟩ 3 (Nat.le_of_ble_eq_true (by decide +kernel))⟩

end Spectrum
