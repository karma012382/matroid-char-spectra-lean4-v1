import Spectrum.Exch
set_option genInjectivity false
set_option genCtorIdx false
namespace Spectrum
open SignP LiftP DesignKit

def stE (g : Nat) : Stp → Cyc
  | .D => .four (g+1) g (g+2)
  | .S => .four (g+1) 1 (g+2)
  | .C => .two (g+1) (g+2)

def enE (fin : Bool) (g : Nat) : Cyc := match fin with
  | true => .two (g+1) 0
  | false => .mis (g+1) 0
def cyE (fin : Bool) (w : List Stp) (g : Nat) : Cyc := match nthO w g with
  | some s => stE g s
  | none => bif Nat.beq g w.length then enE fin g else .mis 1 0
def prE (fin : Bool) (w : List Stp) : Prog := ⟨w.length + 2, w.length + 2, cyE fin w⟩

def stV : Stp → Nat → Nat → Nat
  | .D, a, b => b + a
  | .S, _, b => b + 1
  | .C, _, b => b

def pV (w : List Stp) : Nat → Nat × Nat
  | 0 => (0, 1)
  | g+1 => ((pV w g).2, match nthO w g with
    | some s => stV s (pV w g).1 (pV w g).2
    | none => (pV w g).2)

def vI (w : List Stp) (m : Nat) : Nat := (pV w m).1

def vE' (w : List Stp) : Nat := vI w (w.length + 1)

def WF (w : List Stp) : Prop := ∀ s, nthO w 0 = some s → s = .C

theorem cyE_some {b : Bool} {w : List Stp} {g : Nat} {s : Stp} (h : nthO w g = some s) : cyE b w g = stE g s := by
  unfold cyE; rw [h]
theorem cyE_end (b : Bool) (w : List Stp) : cyE b w w.length = enE b w.length := by
  unfold cyE; rw [nthO_ge (Nat.le_refl _), beq_refl']; rfl
theorem cyE_last (b : Bool) (w : List Stp) : cyE b w (w.length + 1) = .mis 1 0 := by
  unfold cyE
  rw [nthO_ge (Nat.le_succ _), nbeqF (Nat.ne_of_gt (Nat.lt_succ_self _))]; rfl
theorem vI_some {w : List Stp} {g : Nat} {s : Stp} (h : nthO w g = some s) : vI w (g+2) = stV s (vI w g) (vI w (g+1)) := by
  show (match nthO w g with
    | some s => stV s (pV w g).1 (pV w g).2
    | none => (pV w g).2) = _
  rw [h]; rfl

theorem wf_pos {w : List Stp} (hw : WF w) {g : Nat} {s : Stp} (h : nthO w g = some s) (hs : s ≠ .C) : g ≠ 0 :=
  fun e => by rw [e] at h; exact hs (hw s h)
theorem DneC : Stp.D ≠ Stp.C := fun h => Stp.noConfusion h
theorem SneC : Stp.S ≠ Stp.C := fun h => Stp.noConfusion h

theorem prE_idx (b : Bool) {w : List Stp} (hw : WF w) : (prE b w).Idx := by
  refine ⟨Nat.succ_pos _, fun g hg => ?_⟩
  show (cyE b w g).idx (w.length + 2)
  cases g_cases hg with
  | inl h =>
    obtain ⟨s, hs, hl⟩ := h
    rw [cyE_some hs]
    have h0 : g < w.length + 2 := Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hl)
    have h1 : g + 1 < w.length + 2 := Nat.succ_lt_succ (Nat.lt_succ_of_lt hl)
    have h2 : g + 2 < w.length + 2 := Nat.succ_lt_succ (Nat.succ_lt_succ hl)
    have n1 : g + 1 ≠ g + 2 := Nat.ne_of_lt (Nat.lt_succ_self _)
    cases s with
    | D => exact ⟨⟨h1, h0, h2⟩, ⟨n1, Nat.ne_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self g))⟩, sne, wf_pos hw hs DneC, sne⟩
    | S => exact ⟨⟨h1, Nat.succ_lt_succ (Nat.succ_pos _), h2⟩, ⟨n1, Nat.ne_of_lt (Nat.succ_lt_succ (Nat.succ_pos _))⟩,
        sne, sne, sne⟩
    | C => exact ⟨⟨h1, h2⟩, n1⟩
  | inr h => cases h with
    | inl e =>
      rw [e, cyE_end]
      cases b with
      | true => exact ⟨⟨Nat.lt_succ_self _, Nat.succ_pos _⟩, sne⟩
      | false => exact ⟨⟨Nat.lt_succ_self _, Nat.succ_pos _⟩, sne⟩
    | inr e => rw [e, cyE_last]; exact ⟨⟨Nat.succ_lt_succ (Nat.succ_pos _), Nat.succ_pos _⟩, sne⟩

section
variable {R : Type} (S : CR R)

def vC (w : List Stp) (m : Nat) : R := S.ofInt (vI w m : Int)

theorem prE_val (b : Bool) {w : List Stp} (h : b = true → S.ofInt (vE' w : Int) = S.zero) : (prE b w).Val S (vC S w) := by
  refine ⟨S.ofInt_zero, fun g hg => ?_⟩
  show (cyE b w g).val S (vC S w)
  cases g_cases hg with
  | inl h' =>
    obtain ⟨s, hs, _⟩ := h'
    rw [cyE_some hs]
    cases s with
    | D =>
      show S.add (S.ofInt (vI w (g+1) : Int)) (S.ofInt (vI w g : Int)) = S.ofInt (vI w (g+2) : Int)
      rw [vI_some hs]; exact (ofN_add _ _).symm
    | S =>
      show S.add (S.ofInt (vI w (g+1) : Int)) (S.ofInt ((1:Nat) : Int)) = S.ofInt (vI w (g+2) : Int)
      rw [vI_some hs]; exact (ofN_add _ _).symm
    | C =>
      show S.ofInt (vI w (g+1) : Int) = S.ofInt (vI w (g+2) : Int)
      rw [vI_some hs]; rfl
  | inr h' => cases h' with
    | inl e =>
      rw [e, cyE_end]
      cases b with
      | true => exact (h rfl).trans S.ofInt_zero.symm
      | false => exact trivial
    | inr e => rw [e, cyE_last]; exact trivial

theorem prE_gen (b : Bool) {w : List Stp} (hw : WF w) (h1 : S.one ≠ S.zero) (h : b = false → S.ofInt (vE' w : Int) ≠ S.zero) :
    (prE b w).Gen S (vC S w) := by
  intro g hg
  show (cyE b w g).gen S (vC S w)
  cases g_cases hg with
  | inl h' =>
    obtain ⟨s, hs, _⟩ := h'
    rw [cyE_some hs]
    cases s with
    | D => exact fun e => absurd e (Nat.ne_of_gt (Nat.lt_succ_self g))
    | S => exact fun e => absurd (Nat.succ.inj e) (wf_pos hw hs SneC)
    | C => trivial
  | inr h' => cases h' with
    | inl e =>
      rw [e, cyE_end]
      cases b with
      | true => exact trivial
      | false => exact fun e => h rfl (e.trans S.ofInt_zero)
    | inr e =>
      rw [e, cyE_last]
      show S.ofInt 1 ≠ S.ofInt 0
      rw [S.ofInt_one, S.ofInt_zero]; exact h1

end

section
variable {R : Type} {S : CR R}

theorem gap_chain {b : Bool} {w : List Stp} (hw : WF w) {κ : Lab → R} (H : Weak S (prE b w) κ) :
    ∀ g, g ≤ w.length →
      S.op.sub (gap S κ g) (gap S κ 0) = S.mul (S.ofInt (vI w g : Int)) (S.op.sub (gap S κ 1) (gap S κ 0)) ∧
      S.op.sub (gap S κ (g+1)) (gap S κ 0) = S.mul (S.ofInt (vI w (g+1) : Int)) (S.op.sub (gap S κ 1) (gap S κ 0)) := by
  have HI := prE_idx b hw
  generalize hG : gap S κ = G
  have hG' : ∀ m, gap S κ m = G m := fun m => by rw [hG]
  intro g
  induction g with
  | zero =>
    intro _
    refine ⟨?_, ?_⟩
    · show S.add (G 0) (S.neg (G 0)) = S.mul (S.ofInt 0) _
      rw [S.add_neg, S.ofInt_zero, S.zero_mul]
    · show _ = S.mul (S.ofInt 1) _
      rw [S.ofInt_one, S.one_mul]
  | succ g ih =>
    intro hg
    obtain ⟨i0, i1⟩ := ih (Nat.le_of_succ_le hg)
    refine ⟨i1, ?_⟩
    obtain ⟨s, hs⟩ := nthO_lt hg
    have hc : (prE b w).cy g = stE g s := cyE_some hs
    have hgG : g < (prE b w).G := Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hg)
    show S.op.sub (G (g+2)) (G 0) = S.mul (S.ofInt (vI w (g+2) : Int)) _
    rw [vI_some hs]
    cases s with
    | D =>
      have r := rel_four H HI hgG hc
      rw [hG', hG', hG', hG'] at r
      show _ = S.mul (S.ofInt ((vI w (g+1) + vI w g : Nat) : Int)) _
      rw [ofN_add, S.add_mul, ← i0, ← i1, mv r.symm]
      exact ringR S (envR S.zero [G (g+1), G 0, G g]) (eop.sub (eop.sub (.add (.v 0) (.v 2)) (.v 1)) (.v 1))
        (.add (eop.sub (.v 0) (.v 1)) (eop.sub (.v 2) (.v 1))) (by decide +kernel)
    | S =>
      have r := rel_four H HI hgG hc
      rw [hG', hG', hG', hG'] at r
      show _ = S.mul (S.ofInt ((vI w (g+1) + 1 : Nat) : Int)) _
      rw [ofN_add, S.add_mul, ← i1, mv r.symm]
      show _ = S.add _ (S.mul (S.ofInt 1) _)
      rw [S.ofInt_one, S.one_mul]
      exact ringR S (envR S.zero [G (g+1), G 0, G 1]) (eop.sub (eop.sub (.add (.v 0) (.v 2)) (.v 1)) (.v 1))
        (.add (eop.sub (.v 0) (.v 1)) (eop.sub (.v 2) (.v 1))) (by decide +kernel)
    | C =>
      have r := rel_two H HI hgG hc
      rw [hG', hG'] at r
      show _ = S.mul (S.ofInt ((vI w (g+1) : Nat) : Int)) _
      rw [← i1, r]

end

section
variable {K : Type} (F : DField K) {w : List Stp} (hw : WF w)

theorem prE_G (b : Bool) (w : List Stp) : 0 < (prE b w).G := Nat.succ_pos _

theorem forceT (h : RepOver F (MP (prE true w) (prE_idx true hw) (prE_G true w))) : F.ofInt (vE' w : Int) = F.zero := by
  obtain ⟨κ, H⟩ := MP_exact _ _ _ F h
  have HI := prE_idx true hw
  have k := (gap_chain hw H.toWeak w.length (Nat.le_refl _)).2
  have r1 := rel_two H.toWeak HI (g := w.length) (Nat.lt_succ_of_lt (Nat.lt_succ_self _)) (cyE_end true w)
  have r2 := rel_mis H HI (g := w.length + 1) (Nat.lt_succ_self _) (cyE_last true w)
  rw [r1] at k
  have k' : F.mul (F.ofInt (vE' w : Int)) (F.toCR.op.sub (gap F.toCR κ 1) (gap F.toCR κ 0)) = F.zero :=
    k.symm.trans (F.toCR.add_neg _)
  exact (F.mul_eq_zero k').elim id (fun h => absurd (F.toCR.eq_of_sub h) r2)

theorem forceF (h : RepOver F (MP (prE false w) (prE_idx false hw) (prE_G false w))) : F.ofInt (vE' w : Int) ≠ F.zero := by
  intro h0
  obtain ⟨κ, H⟩ := MP_exact _ _ _ F h
  have HI := prE_idx false hw
  have k := (gap_chain hw H.toWeak w.length (Nat.le_refl _)).2
  have r := rel_mis H HI (g := w.length) (Nat.lt_succ_of_lt (Nat.lt_succ_self _)) (cyE_end false w)
  have k' : F.toCR.op.sub (gap F.toCR κ (w.length+1)) (gap F.toCR κ 0) = F.zero := by
    refine k.trans ?_
    show F.mul (F.ofInt (vE' w : Int)) _ = _
    rw [h0]; exact F.toCR.zero_mul _
  exact r (F.toCR.eq_of_sub k')

end
end Spectrum
