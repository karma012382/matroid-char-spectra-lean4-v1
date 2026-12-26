import SignP.Force
import SignP.Fields
set_option genInjectivity false
set_option genCtorIdx false
namespace SignP
open LiftP DesignKit

inductive Stp where
  | D
  | S
  | C

def nthO : List Stp → Nat → Option Stp
  | [], _ => none
  | s :: _, 0 => some s
  | _ :: l, g+1 => nthO l g

def stepC (g : Nat) : Stp → Cyc
  | .D => .four (g+1) (g+1) (g+2)
  | .S => .four (g+1) 1 (g+2)
  | .C => .two (g+1) (g+2)
def cyW (w : List Stp) (g : Nat) : Cyc := match nthO w g with
  | some s => stepC g s
  | none => bif Nat.beq g w.length then .two (g+1) 0 else .mis 1 0
def progW (w : List Stp) : Prog := ⟨w.length + 2, w.length + 2, cyW w⟩

def stepV : Stp → Nat → Nat
  | .D, v => v + v
  | .S, v => v + 1
  | .C, v => v

def vl (w : List Stp) : Nat → Nat
  | 0 => 1
  | g+1 => match nthO w g with
    | some s => stepV s (vl w g)
    | none => vl w g

def vM (w : List Stp) : Nat → Nat
  | 0 => 0
  | m+1 => vl w m

theorem none_ne {s : Stp} : (none : Option Stp) ≠ some s := fun h =>
  Bool.noConfusion (congrArg (fun o : Option Stp => match o with
    | none => true
    | some _ => false) h)
theorem nthO_lt {g : Nat} : ∀ {w : List Stp}, g < w.length → ∃ s, nthO w g = some s
  | [], h => absurd h (Nat.not_lt_zero g)
  | s :: w, h => by
    cases g with
    | zero => exact ⟨s, rfl⟩
    | succ g => exact nthO_lt (w := w) (Nat.lt_of_succ_lt_succ h)
theorem nthO_ge {g : Nat} : ∀ {w : List Stp}, w.length ≤ g → nthO w g = none
  | [], _ => rfl
  | s :: w, h => by
    cases g with
    | zero => exact absurd h (Nat.not_succ_le_zero _)
    | succ g => exact nthO_ge (w := w) (Nat.le_of_succ_le_succ h)
theorem nthO_some {g : Nat} {s : Stp} {w : List Stp} (h : nthO w g = some s) : g < w.length := by
  cases Nat.lt_or_ge g w.length with
  | inl h' => exact h'
  | inr h' => rw [nthO_ge h'] at h; exact absurd h none_ne
theorem cyW_some {w : List Stp} {g : Nat} {s : Stp} (h : nthO w g = some s) : cyW w g = stepC g s := by
  unfold cyW; rw [h]
theorem cyW_end (w : List Stp) : cyW w w.length = .two (w.length + 1) 0 := by
  unfold cyW; rw [nthO_ge (Nat.le_refl _), beq_refl']; rfl
theorem cyW_last (w : List Stp) : cyW w (w.length + 1) = .mis 1 0 := by
  unfold cyW
  rw [nthO_ge (Nat.le_succ _), nbeqF (Nat.ne_of_gt (Nat.lt_succ_self _))]; rfl
theorem vl_some {w : List Stp} {g : Nat} {s : Stp} (h : nthO w g = some s) : vl w (g+1) = stepV s (vl w g) := by
  show (match nthO w g with
    | some s => stepV s (vl w g)
    | none => vl w g) = _
  rw [h]

theorem g_cases {w : List Stp} {g : Nat} (h : g < w.length + 2) :
    (∃ s, nthO w g = some s ∧ g < w.length) ∨ g = w.length ∨ g = w.length + 1 := by
  cases lt_cases_succ h with
  | inr e => exact Or.inr (Or.inr e)
  | inl h => cases lt_cases_succ h with
    | inr e => exact Or.inr (Or.inl e)
    | inl h => obtain ⟨s, hs⟩ := nthO_lt h; exact Or.inl ⟨s, hs, h⟩

theorem sne {n : Nat} : n + 1 ≠ 0 := fun h => Nat.noConfusion h

theorem progW_idx (w : List Stp) : (progW w).Idx := by
  refine ⟨Nat.succ_pos _, fun g hg => ?_⟩
  show (cyW w g).idx (w.length + 2)
  cases g_cases hg with
  | inl h =>
    obtain ⟨s, hs, hl⟩ := h
    rw [cyW_some hs]
    have h1 : g + 1 < w.length + 2 := Nat.succ_lt_succ (Nat.lt_succ_of_lt hl)
    have h2 : g + 2 < w.length + 2 := Nat.succ_lt_succ (Nat.succ_lt_succ hl)
    have n1 : g + 1 ≠ g + 2 := Nat.ne_of_lt (Nat.lt_succ_self _)
    cases s with
    | D => exact ⟨⟨h1, h1, h2⟩, ⟨n1, n1⟩, sne, sne, sne⟩
    | S => exact ⟨⟨h1, Nat.succ_lt_succ (Nat.succ_pos _), h2⟩, ⟨n1, Nat.ne_of_lt (Nat.succ_lt_succ (Nat.succ_pos _))⟩,
        sne, sne, sne⟩
    | C => exact ⟨⟨h1, h2⟩, n1⟩
  | inr h => cases h with
    | inl e => rw [e, cyW_end]; exact ⟨⟨Nat.lt_succ_self _, Nat.succ_pos _⟩, sne⟩
    | inr e => rw [e, cyW_last]; exact ⟨⟨Nat.succ_lt_succ (Nat.succ_pos _), Nat.succ_pos _⟩, sne⟩

section
variable {R : Type} {S : CR R}

theorem ofN_add (a b : Nat) : S.ofInt ((a + b : Nat) : Int) = S.add (S.ofInt (a : Int)) (S.ofInt (b : Int)) :=
  S.ofInt_add (a : Int) (b : Int)

theorem force_ex {w : List Stp} {κ : Lab → R} (H : Exact S (progW w) κ) :
    ∃ d, d ≠ S.zero ∧ S.mul (S.ofInt (vl w w.length : Int)) d = S.zero := by
  have HI := progW_idx w
  generalize hG : gap S κ = G
  have hG' : ∀ m, gap S κ m = G m := fun m => by rw [hG]
  have key : ∀ g, g ≤ w.length → S.op.sub (G (g+1)) (G 0) = S.mul (S.ofInt (vl w g : Int)) (S.op.sub (G 1) (G 0)) := by
    intro g
    induction g with
    | zero => intro _; show _ = S.mul (S.ofInt 1) _; rw [S.ofInt_one, S.one_mul]
    | succ g ih =>
      intro hg
      have ih := ih (Nat.le_of_succ_le hg)
      obtain ⟨s, hs⟩ := nthO_lt hg
      have hc : (progW w).cy g = stepC g s := cyW_some hs
      have hgG : g < (progW w).G := Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hg)
      rw [vl_some hs]
      cases s with
      | D =>
        have r := rel_four H.toWeak HI hgG hc
        rw [hG', hG', hG'] at r
        show _ = S.mul (S.ofInt ((vl w g + vl w g : Nat) : Int)) _
        rw [ofN_add, S.add_mul, ← ih, mv r.symm]
        exact ringR S (envR S.zero [G (g+1), G 0]) (eop.sub (eop.sub (.add (.v 0) (.v 0)) (.v 1)) (.v 1))
          (.add (eop.sub (.v 0) (.v 1)) (eop.sub (.v 0) (.v 1))) (by decide +kernel)
      | S =>
        have r := rel_four H.toWeak HI hgG hc
        rw [hG', hG', hG', hG'] at r
        show _ = S.mul (S.ofInt ((vl w g + 1 : Nat) : Int)) _
        rw [ofN_add, S.add_mul, ← ih, mv r.symm]
        show _ = S.add _ (S.mul (S.ofInt 1) _)
        rw [S.ofInt_one, S.one_mul]
        exact ringR S (envR S.zero [G (g+1), G 0, G 1]) (eop.sub (eop.sub (.add (.v 0) (.v 2)) (.v 1)) (.v 1))
          (.add (eop.sub (.v 0) (.v 1)) (eop.sub (.v 2) (.v 1))) (by decide +kernel)
      | C =>
        have r := rel_two H.toWeak HI hgG hc
        rw [hG', hG'] at r
        show _ = S.mul (S.ofInt ((vl w g : Nat) : Int)) _
        rw [← ih, r]
  have r1 := rel_two H.toWeak HI (g := w.length) (Nat.lt_succ_of_lt (Nat.lt_succ_self _)) (cyW_end w)
  have r2 := rel_mis H HI (g := w.length + 1) (Nat.lt_succ_self _) (cyW_last w)
  rw [hG', hG'] at r1 r2
  refine ⟨S.op.sub (G 1) (G 0), fun h => r2 (S.eq_of_sub h), ?_⟩
  rw [← key w.length (Nat.le_refl _), r1]; exact S.add_neg _

end

theorem force_word {K : Type} (F : DField K) {w : List Stp} {V : Fin (nP (progW w)) → V3 K}
    (h : ∀ x y z, nbF (progW w) x y z = false ↔ det3 F.toCR.op (V x) (V y) (V z) ≠ F.zero) :
    F.ofInt (vl w w.length : Int) = F.zero := by
  obtain ⟨W, hW⟩ := lrep_of h
  obtain ⟨κ, H⟩ := normal_form (progW_idx w) (Nat.succ_pos _) hW
  obtain ⟨d, hd, e⟩ := force_ex H
  exact (F.mul_eq_zero e).elim id (fun h => absurd h hd)

section
variable {R : Type} (S : CR R)

theorem progW_val0 (P : Prog) : P.Val S (fun _ => S.zero) := by
  refine ⟨rfl, fun g _ => ?_⟩
  cases P.cy g with
  | four i j k => exact S.add_zero _
  | two i k => rfl
  | mis i k => trivial

def vF (w : List Stp) (m : Nat) : R := S.ofInt (vM w m : Int)

theorem progW_val {w : List Stp} (h : S.ofInt (vl w w.length : Int) = S.zero) : (progW w).Val S (vF S w) := by
  refine ⟨S.ofInt_zero, fun g hg => ?_⟩
  show (cyW w g).val S (vF S w)
  cases g_cases hg with
  | inl h' =>
    obtain ⟨s, hs, _⟩ := h'
    rw [cyW_some hs]
    cases s with
    | D =>
      show S.add (S.ofInt (vl w g : Int)) (S.ofInt (vl w g : Int)) = S.ofInt (vl w (g+1) : Int)
      rw [vl_some hs]; exact (ofN_add _ _).symm
    | S =>
      show S.add (S.ofInt (vl w g : Int)) (S.ofInt ((1:Nat) : Int)) = S.ofInt (vl w (g+1) : Int)
      rw [vl_some hs]; exact (ofN_add _ _).symm
    | C =>
      show S.ofInt (vl w g : Int) = S.ofInt (vl w (g+1) : Int)
      rw [vl_some hs]; rfl
  | inr h' => cases h' with
    | inl e => rw [e, cyW_end]; exact h.trans S.ofInt_zero.symm
    | inr e => rw [e, cyW_last]; exact trivial

end

structure WOK (p : Nat) (w : List Stp) : Prop where
  last : vl w w.length = p
  dbl : ∀ g, nthO w g = some .D → vl w g < p ∧ 2 < p
  inc : nthO w 0 = some .S → 2 < p

theorem vl_pos (w : List Stp) : ∀ g, 0 < vl w g
  | 0 => Nat.succ_pos 0
  | g+1 => by
    cases h : nthO w g with
    | none =>
      show 0 < (match nthO w g with
        | some s => stepV s (vl w g)
        | none => vl w g)
      rw [h]; exact vl_pos w g
    | some s =>
      rw [vl_some h]
      cases s with
      | D => exact Nat.lt_of_lt_of_le (vl_pos w g) (Nat.le_add_right _ _)
      | S => exact Nat.succ_pos _
      | C => exact vl_pos w g

theorem small_ne {p : Nat} (hp : IsPrime p) {K : Type} (F : DField K) (h : F.ofInt p = F.zero) {n : Nat} (h0 : 0 < n) (hn : n < p) :
    F.ofInt (n : Int) ≠ F.zero := by
  intro e
  have hz : ¬ Cg p (n : Int) 0 := fun hc => Nat.not_le_of_lt hn (le_of_dvd' h0 (dvd_of_cg hc))
  obtain ⟨b, z, hb⟩ := resP_inv hp _ hz
  rw [zsub0] at hb
  have h1 : F.ofInt ((n : Int) * b - 1) = F.zero := by
    rw [hb, F.ofInt_mul, h]; exact F.toCR.zero_mul _
  rw [Int.sub_eq_add_neg, F.ofInt_add, F.ofInt_mul, e, F.toCR.zero_mul, F.toCR.zero_add, F.ofInt_neg, F.ofInt_one] at h1
  exact neg_ne F F.one_ne h1

end SignP
