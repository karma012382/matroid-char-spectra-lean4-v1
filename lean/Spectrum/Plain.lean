import Spectrum.Main
set_option genInjectivity false
set_option genCtorIdx false
namespace Spectrum
open SignP LiftP DesignKit

section
variable {R : Type} {S : CR R}

theorem gap_plain {w : List Stp} {κ : Lab → R} (H : Weak S (progW w) κ) : ∀ g, g ≤ w.length →
    S.op.sub (gap S κ (g+1)) (gap S κ 0) = S.mul (S.ofInt (vl w g : Int)) (S.op.sub (gap S κ 1) (gap S κ 0)) := by
  have HI := progW_idx w
  generalize hG : gap S κ = G
  have hG' : ∀ m, gap S κ m = G m := fun m => by rw [hG]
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
      have r := rel_four H HI hgG hc
      rw [hG', hG', hG'] at r
      show _ = S.mul (S.ofInt ((vl w g + vl w g : Nat) : Int)) _
      rw [ofN_add, S.add_mul, ← ih, mv r.symm]
      exact ringR S (envR S.zero [G (g+1), G 0]) (eop.sub (eop.sub (.add (.v 0) (.v 0)) (.v 1)) (.v 1))
        (.add (eop.sub (.v 0) (.v 1)) (eop.sub (.v 0) (.v 1))) (by decide +kernel)
    | S =>
      have r := rel_four H HI hgG hc
      rw [hG', hG', hG', hG'] at r
      show _ = S.mul (S.ofInt ((vl w g + 1 : Nat) : Int)) _
      rw [ofN_add, S.add_mul, ← ih, mv r.symm]
      show _ = S.add _ (S.mul (S.ofInt 1) _)
      rw [S.ofInt_one, S.one_mul]
      exact ringR S (envR S.zero [G (g+1), G 0, G 1]) (eop.sub (eop.sub (.add (.v 0) (.v 2)) (.v 1)) (.v 1))
        (.add (eop.sub (.v 0) (.v 1)) (eop.sub (.v 2) (.v 1))) (by decide +kernel)
    | C =>
      have r := rel_two H HI hgG hc
      rw [hG', hG'] at r
      show _ = S.mul (S.ofInt ((vl w g : Nat) : Int)) _
      rw [← ih, r]

theorem dbl_hidden {P : Prog} {κ : Lab → R} (H : Exact S P κ) (HI : P.Idx) {g i k : Nat} (hg : g < P.G)
    (e : P.cy g = .four i i k) : gap S κ i ≠ gap S κ 0 ∧ S.ofInt 2 ≠ S.zero := by
  have hi := HI.2 g hg
  rw [e] at hi
  obtain ⟨⟨iK, _, kK⟩, _⟩ := hi
  have okB : ∀ {r}, r < 4 → (Lab.B g r).ok P := fun hr => ⟨hg, by rw [e]; exact hr⟩
  have okC : ∀ {r}, r < 4 → (Lab.C g r).ok P := fun hr => ⟨hg, by rw [e]; exact hr⟩
  have bb : ∀ {r r' m s}, incC (.four i i k) r r' m s = true → inc P (.A m s) (.B g r) (.C g r') = true := fun {r r' m s} h => by
    show (Nat.beq g g && incC (P.cy g) r r' m s) = true
    rw [beq_refl', e]; exact h
  have bf : ∀ {r r' m s}, incC (.four i i k) r r' m s = false → inc P (.A m s) (.B g r) (.C g r') = false := fun {r r' m s} h => by
    show (Nat.beq g g && incC (P.cy g) r r' m s) = false
    rw [beq_refl', e]; exact h
  have c : ∀ r r' m s, r < 4 → r' < 4 → m < P.K → incC (.four i i k) r r' m s = true →
      κ (.A m s) = S.op.sub (κ (.C g r')) (κ (.B g r)) := fun r r' m s hr hr' hm h =>
    mv (H.col m s g r g r' hm (okB hr) (okC hr') (bb h))
  have t : ∀ m, (Nat.beq m m && true) = true := fun m => by rw [beq_refl']; rfl
  have a1 := c 0 0 i true (by decide) (by decide) iK (t i)
  have a2 := c 0 3 i false (by decide) (by decide) iK (t i)
  have a3 := c 3 2 i false (by decide) (by decide) iK (t i)
  have a4 := c 3 3 0 false (by decide) (by decide) HI.1 rfl
  refine ⟨fun h => ?_, fun h2 => ?_⟩
  · refine H.non 0 true g 3 g 0 HI.1 (okB (by decide)) (okC (by decide)) (bf rfl) ?_
    unfold gap at h
    rw [a1, a2, a4] at h

    refine (S.eq_of_sub ?_).symm
    have h' : S.op.sub (S.op.sub (S.op.sub (κ (.C g 0)) (κ (.B g 0))) (S.op.sub (κ (.C g 3)) (κ (.B g 0))))
        (S.op.sub (κ (.A 0 true)) (S.op.sub (κ (.C g 3)) (κ (.B g 3)))) = S.zero := by rw [h]; exact S.add_neg _
    refine Eq.trans ?_ h'
    exact ringR S (envR S.zero [κ (.C g 0), κ (.B g 0), κ (.C g 3), κ (.B g 3), κ (.A 0 true)])
      (eop.sub (.v 0) (.add (.v 4) (.v 3)))
      (eop.sub (eop.sub (eop.sub (.v 0) (.v 1)) (eop.sub (.v 2) (.v 1))) (eop.sub (.v 4) (eop.sub (.v 2) (.v 3)))) (by decide +kernel)
  · refine H.non 0 false g 0 g 2 HI.1 (okB (by decide)) (okC (by decide)) (bf rfl) ?_
    have h3 := a2.symm.trans a3
    rw [a4]
    refine S.eq_of_sub ?_
    have h' : S.op.sub (S.op.sub (κ (.C g 3)) (κ (.B g 0))) (S.op.sub (κ (.C g 2)) (κ (.B g 3))) = S.zero := by
      rw [h3]; exact S.add_neg _
    have e1 : S.op.sub (S.add (S.op.sub (κ (.C g 3)) (κ (.B g 3))) (κ (.B g 0))) (κ (.C g 2)) =
        S.add (S.op.sub (S.op.sub (κ (.C g 3)) (κ (.B g 0))) (S.op.sub (κ (.C g 2)) (κ (.B g 3))))
          (S.mul (S.ofInt 2) (S.op.sub (κ (.B g 0)) (κ (.B g 3)))) :=
      ringR S (envR S.zero [κ (.C g 3), κ (.B g 0), κ (.C g 2), κ (.B g 3)])
        (eop.sub (.add (eop.sub (.v 0) (.v 3)) (.v 1)) (.v 2))
        (.add (eop.sub (eop.sub (.v 0) (.v 1)) (eop.sub (.v 2) (.v 3))) (.mul (.c 2) (eop.sub (.v 1) (.v 3)))) (by decide +kernel)
    refine e1.trans ?_
    rw [h', h2, S.zero_mul, S.add_zero]

end

def MW (w : List Stp) : Mat3 (nP (progW w)) := MP (progW w) (progW_idx w) (Nat.succ_pos _)

theorem plain_dbl {K : Type} (F : DField K) {w : List Stp} (h : RepOver F (MW w)) {g : Nat} (hg : nthO w g = some .D) :
    F.ofInt (vl w g : Int) ≠ F.zero ∧ F.ofInt 2 ≠ F.zero := by
  obtain ⟨κ, H⟩ := MP_exact _ _ _ F h
  have hl := nthO_some hg
  have hx := dbl_hidden H (progW_idx w) (g := g) (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hl)) (cyW_some hg)
  refine ⟨fun h0 => hx.1 (F.toCR.eq_of_sub ?_), hx.2⟩
  refine (gap_plain H.toWeak g (Nat.le_of_lt hl)).trans ?_
  show F.mul (F.ofInt (vl w g : Int)) _ = _
  rw [h0]; exact F.toCR.zero_mul _
theorem plain_end {K : Type} (F : DField K) {w : List Stp} (h : RepOver F (MW w)) : F.ofInt (vl w w.length : Int) = F.zero := by
  obtain ⟨V, hV⟩ := h
  exact force_word F hV

theorem plain6 {K : Type} (F : DField K) : ¬ RepOver F (MW (word 6)) := by
  intro h
  have e6 : F.ofInt (6 : Int) = F.zero := plain_end F h
  have e3 : F.ofInt (3 : Int) ≠ F.zero := (plain_dbl F h (g := 2) rfl).1
  have e2 : F.ofInt (2 : Int) ≠ F.zero := (plain_dbl F h (g := 0) rfl).2
  have e : F.mul (F.ofInt (2 : Int)) (F.ofInt (3 : Int)) = F.zero := (F.ofInt_mul 2 3).symm.trans e6
  exact (F.mul_eq_zero e).elim e2 e3

theorem plain15 (c : Nat) : CharIn (MW (word 15)) c ↔ c = 5 := by
  constructor
  · intro ⟨K, F, hc, h⟩
    have e15 : F.ofInt (15 : Int) = F.zero := plain_end F h
    have e3 : F.ofInt (3 : Int) ≠ F.zero := (plain_dbl F h (g := 2) rfl).1
    have e : F.mul (F.ofInt (3 : Int)) (F.ofInt (5 : Int)) = F.zero := (F.ofInt_mul 3 5).symm.trans e15
    have e5 : F.ofInt ((5 : Nat) : Int) = F.zero := (F.mul_eq_zero e).elim (fun h => absurd h e3) id
    exact hasChar_uniq F hc (hasChar_of F p5 e5)
  · intro e
    subst e
    obtain ⟨k, K, F, hk, hq, h0⟩ := exists_big p5 (C2 (nP (progW (word 15))) + C3 (nP (progW (word 15))))
    have hc := hasChar_of F p5 h0
    have e15 : F.ofInt (vl (word 15) (word 15).length : Int) = F.zero :=
      (hc _).2 ⟨3, rfl⟩
    have nz : ∀ a : Nat, dvdB 5 a = false → F.ofInt (a : Int) ≠ F.zero := fun a ha h => by
      obtain ⟨z, hz⟩ := (hc _).1 h
      exact dvdB_false (Nat.succ_pos 4) ha ⟨z, by rw [zsub0]; exact hz⟩
    refine ⟨K, F, hc, MP_rep _ _ _ F (progW_val F.toCR e15) ?_ (hq.atLeast (Nat.le_refl _)) hk⟩
    intro g hg
    have hg : g < 8 := hg
    have two := nz 2 rfl
    match g, hg with
    | 0, _ => exact fun _ => ⟨two, nz 1 rfl⟩
    | 1, _ => exact fun e => Nat.noConfusion (Nat.succ.inj e)
    | 2, _ => exact fun _ => ⟨two, nz 3 rfl⟩
    | 3, _ => exact fun e => Nat.noConfusion (Nat.succ.inj e)
    | 4, _ => exact fun _ => ⟨two, nz 7 rfl⟩
    | 5, _ => exact fun e => Nat.noConfusion (Nat.succ.inj e)
    | 6, _ => exact trivial
    | 7, _ =>
      show F.ofInt 1 ≠ F.ofInt 0
      rw [F.ofInt_one, F.toCR.ofInt_zero]; exact F.one_ne
    | g+8, h => exact absurd h (Nat.not_lt_of_le (Nat.le_add_left 8 g))

end Spectrum
