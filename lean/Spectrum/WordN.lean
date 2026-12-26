import Spectrum.Chain
set_option genInjectivity false
set_option genCtorIdx false
namespace Spectrum
open SignP LiftP DesignKit

def wordNF : Nat → Nat → List Stp
  | 0, _ => []
  | f+1, m => bif Nat.ble m 1 then [] else wordNF f (hf m) ++ (bif Nat.beq (bt m) 0 then [.C, .D] else [.C, .D, .S])

def wordN (m : Nat) : List Stp := wordNF m m

theorem pV_app {w w' : List Stp} : ∀ {g : Nat}, g ≤ w.length → pV (w ++ w') g = pV w g
  | 0, _ => rfl
  | g+1, h => by
    have h2 : nthO (w ++ w') g = nthO w g := nthO_appL h
    show ((pV (w ++ w') g).2, match nthO (w ++ w') g with
      | some s => stV s (pV (w ++ w') g).1 (pV (w ++ w') g).2
      | none => (pV (w ++ w') g).2) = _
    rw [h2, pV_app (Nat.le_of_succ_le h)]; rfl

theorem szS_app {b : Bool} {w w' : List Stp} : ∀ {g : Nat}, g ≤ w.length → szS (cyE b (w ++ w')) g = szS (cyE b w) g
  | 0, _ => rfl
  | g+1, h => by
    obtain ⟨s, hs⟩ := nthO_lt h
    show (cyE b (w ++ w') g).sz + szS (cyE b (w ++ w')) g = (cyE b w g).sz + szS (cyE b w) g
    rw [szS_app (Nat.le_of_succ_le h), cyE_some hs, cyE_some ((nthO_appL h).trans hs)]

structure WS (m : Nat) (w : List Stp) : Prop where
  wf : WF w
  last : vE' w = m

theorem ws_nil : WS 1 [] := ⟨fun _ h => absurd h none_ne, rfl⟩

theorem wf_app {w w' : List Stp} (h : WF w) (h' : WF w') : WF (w ++ w') := by
  cases w with
  | nil => exact h'
  | cons s l => exact h

theorem ws_CD {m : Nat} {w : List Stp} (h : WS m w) : WS (m + m) (w ++ [.C, .D]) ∧ (w ++ [Stp.C, Stp.D]).length = w.length + 2 ∧
    ∀ b, szS (cyE b (w ++ [.C, .D])) (w.length + 2) = szS (cyE b w) w.length + 6 := by
  have h0 : nthO (w ++ [.C, .D]) w.length = some .C := nthO_appR w 0
  have h1 : nthO (w ++ [.C, .D]) (w.length + 1) = some .D := nthO_appR w 1
  have hl : (w ++ [Stp.C, Stp.D]).length = w.length + 2 := len_app w [.C, .D]
  have hm : (pV w w.length).2 = m := h.last
  refine ⟨⟨wf_app h.wf (fun s hs => (some_inj hs).symm), ?_⟩, hl, fun b => ?_⟩
  · unfold vE'
    rw [hl]
    show vI (w ++ [.C, .D]) (w.length + 1 + 2) = m + m
    rw [vI_some h1, vI_some h0]
    show vI (w ++ [.C, .D]) (w.length + 1) + vI (w ++ [.C, .D]) (w.length + 1) = m + m
    have e : vI (w ++ [.C, .D]) (w.length + 1) = m := by
      show (pV (w ++ [.C, .D]) w.length).2 = m
      rw [pV_app (Nat.le_refl _)]; exact hm
    rw [e]
  · show (cyE b (w ++ [.C, .D]) (w.length + 1)).sz + ((cyE b (w ++ [.C, .D]) w.length).sz + szS (cyE b (w ++ [.C, .D])) w.length) = _
    rw [cyE_some h1, cyE_some h0, szS_app (Nat.le_refl _)]
    show 4 + (2 + szS (cyE b w) w.length) = _
    rw [← Nat.add_assoc, Nat.add_comm]
theorem ws_S {m : Nat} {w : List Stp} (h : WS m w) (hne : 0 < w.length) : WS (m + 1) (w ++ [.S]) ∧
    (w ++ [Stp.S]).length = w.length + 1 ∧ ∀ b, szS (cyE b (w ++ [.S])) (w.length + 1) = szS (cyE b w) w.length + 4 := by
  have h0 : nthO (w ++ [.S]) w.length = some .S := nthO_appR w 0
  have hl : (w ++ [Stp.S]).length = w.length + 1 := len_app w [.S]
  have hm : (pV w w.length).2 = m := h.last
  refine ⟨⟨fun s hs => h.wf s ((nthO_appL hne).symm.trans hs), ?_⟩, hl, fun b => ?_⟩
  · unfold vE'
    rw [hl]
    show vI (w ++ [.S]) (w.length + 2) = m + 1
    rw [vI_some h0]
    show (pV (w ++ [.S]) w.length).2 + 1 = m + 1
    rw [pV_app (Nat.le_refl _), hm]
  · show (cyE b (w ++ [.S]) w.length).sz + szS (cyE b (w ++ [.S])) w.length = _
    rw [cyE_some h0, szS_app (Nat.le_refl _), Nat.add_comm]; rfl

theorem app_CDS : ∀ (w : List Stp), w ++ [Stp.C, Stp.D, Stp.S] = (w ++ [Stp.C, Stp.D]) ++ [Stp.S]
  | [] => rfl
  | s :: w => congrArg (List.cons s) (app_CDS w)

theorem wsc {m m' : Nat} {w : List Stp} (e : m' = m) (h : WS m w) : WS m' w := by rw [e]; exact h

theorem wordNF_spec : ∀ {f m : Nat}, 0 < m → m ≤ f → WS m (wordNF f m) ∧ (wordNF f m).length + 1 = 2 * lgF f m + pcF f m ∧
    ∀ b, szS (cyE b (wordNF f m)) (wordNF f m).length + 4 = 6 * lgF f m + 4 * pcF f m
  | 0, m, h0, h => absurd h (Nat.not_le_of_lt h0)
  | f+1, m, h0, h => by
    show WS m (bif Nat.ble m 1 then [] else wordNF f (hf m) ++ (bif Nat.beq (bt m) 0 then [Stp.C, Stp.D] else [Stp.C, Stp.D, Stp.S])) ∧
      (bif Nat.ble m 1 then [] else wordNF f (hf m) ++ (bif Nat.beq (bt m) 0 then [Stp.C, Stp.D] else [Stp.C, Stp.D, Stp.S])).length + 1
        = 2 * (bif Nat.ble m 1 then 0 else lgF f (hf m) + 1) + (bif Nat.ble m 1 then m else pcF f (hf m) + bt m) ∧
      ∀ b, szS (cyE b (bif Nat.ble m 1 then [] else wordNF f (hf m) ++ (bif Nat.beq (bt m) 0 then [Stp.C, Stp.D] else [Stp.C, Stp.D, Stp.S])))
        (bif Nat.ble m 1 then [] else wordNF f (hf m) ++ (bif Nat.beq (bt m) 0 then [Stp.C, Stp.D] else [Stp.C, Stp.D, Stp.S])).length + 4
          = 6 * (bif Nat.ble m 1 then 0 else lgF f (hf m) + 1) + 4 * (bif Nat.ble m 1 then m else pcF f (hf m) + bt m)
    cases hb : Nat.ble m 1 with
    | true =>
      have e : m = 1 := Nat.le_antisymm (Nat.le_of_ble_eq_true hb) h0
      rw [e]; exact ⟨ws_nil, rfl, fun _ => rfl⟩
    | false =>
      have h2 := ble1 hb
      obtain ⟨hs, hl, hz⟩ := wordNF_spec (hf_pos h2) (hf_fuel h h2)
      have em := hf_bt m
      rw [two_hf] at em
      obtain ⟨d1, d2, d3⟩ := ws_CD hs
      show WS m (wordNF f (hf m) ++ (bif Nat.beq (bt m) 0 then [.C, .D] else [.C, .D, .S])) ∧
        (wordNF f (hf m) ++ (bif Nat.beq (bt m) 0 then [Stp.C, Stp.D] else [Stp.C, Stp.D, Stp.S])).length + 1
          = 2 * (lgF f (hf m) + 1) + (pcF f (hf m) + bt m) ∧ _
      cases lt2 (bt_lt m) with
      | inl e0 =>
        rw [e0] at em ⊢
        refine ⟨wsc em d1, ?_, fun b => ?_⟩
        · show (wordNF f (hf m) ++ [Stp.C, Stp.D]).length + 1 = 2 * lgF f (hf m) + 2 + pcF f (hf m)
          rw [d2, Nat.add_right_comm _ 2 1, hl, Nat.add_right_comm]
        · show szS (cyE b (wordNF f (hf m) ++ [.C, .D])) (wordNF f (hf m) ++ [Stp.C, Stp.D]).length + 4
            = 6 * lgF f (hf m) + 6 + 4 * pcF f (hf m)
          rw [d2, d3 b, Nat.add_right_comm _ 6 4, hz b, Nat.add_right_comm]
      | inr e1 =>
        rw [e1] at em ⊢
        obtain ⟨s1, s2, s3⟩ := ws_S d1 (by rw [d2]; exact Nat.succ_pos _)
        rw [← app_CDS] at s1 s2 s3
        refine ⟨wsc em s1, ?_, fun b => ?_⟩
        · show (wordNF f (hf m) ++ [Stp.C, Stp.D, Stp.S]).length + 1 = 2 * lgF f (hf m) + 2 + (pcF f (hf m) + 1)
          rw [s2, d2]
          show (wordNF f (hf m)).length + 1 + 3 = _
          rw [hl]
          show 2 * lgF f (hf m) + pcF f (hf m) + 2 + 1 = _
          rw [Nat.add_right_comm _ (pcF f (hf m)) 2]; rfl
        · show szS (cyE b (wordNF f (hf m) ++ [.C, .D, .S])) (wordNF f (hf m) ++ [Stp.C, Stp.D, Stp.S]).length + 4
            = 6 * lgF f (hf m) + 6 + (4 * pcF f (hf m) + 4)
          have s4 := s3 b
          rw [d2] at s4
          rw [s2, d2, s4, d3 b]
          show szS (cyE b (wordNF f (hf m))) (wordNF f (hf m)).length + 4 + 10 = _
          rw [hz b]
          show 6 * lgF f (hf m) + 4 * pcF f (hf m) + 6 + 4 = _
          rw [Nat.add_right_comm _ (4 * pcF f (hf m)) 6]; rfl

theorem wordN_ws {N : Nat} (h : 0 < N) : WS N (wordN N) := (wordNF_spec h (Nat.le_refl N)).1
theorem wordN_wf {N : Nat} (h : 0 < N) : WF (wordN N) := (wordN_ws h).wf

def Nn (fin : Bool) (N : Nat) : Nat := nP (prE fin (wordN N))

theorem sz_en (b : Bool) (g : Nat) : (enE b g).sz = 2 := by cases b <;> rfl

theorem arith1 (l p s t : Nat) (h1 : l + 1 = 2 * t + p) (h2 : s + 4 = 6 * t + 4 * p) :
    2 * (l + 2) + ((s + 4) + (s + 4)) + 1 = 16 * t + 10 * p + 3 := by
  rw [h2]
  have e : 2 * (l + 2) = 2 * (l + 1) + 2 := rfl
  rw [e, h1]
  exact Int.ofNat.inj (ringR intCR (envR (0:Int) [(t:Int), (p:Int)])
    (.add (.add (.add (.mul (.c 2) (.add (.mul (.c 2) (.v 0)) (.v 1))) (.c 2))
      (.add (.add (.mul (.c 6) (.v 0)) (.mul (.c 4) (.v 1))) (.add (.mul (.c 6) (.v 0)) (.mul (.c 4) (.v 1))))) (.c 1))
    (.add (.add (.mul (.c 16) (.v 0)) (.mul (.c 10) (.v 1))) (.c 3)) (by decide +kernel))

theorem Nn_eq (b : Bool) {N : Nat} (h : 0 < N) : Nn b N = 16 * lg N + 10 * pc N + 3 := by
  obtain ⟨_, hl, hz⟩ := wordNF_spec h (Nat.le_refl N)
  unfold Nn
  rw [nP_eq]
  show 2 * ((wordN N).length + 2) + (((cyE b (wordN N) ((wordN N).length + 1)).sz + ((cyE b (wordN N) (wordN N).length).sz + szS (cyE b (wordN N)) (wordN N).length)) +
    ((cyE b (wordN N) ((wordN N).length + 1)).sz + ((cyE b (wordN N) (wordN N).length).sz + szS (cyE b (wordN N)) (wordN N).length))) + 1 = _
  rw [cyE_last, cyE_end, sz_en]
  have e : ∀ s : Nat, (Cyc.mis 1 0).sz + (2 + s) = s + 4 := fun s => by
    show 2 + (2 + s) = s + 4
    rw [← Nat.add_assoc, Nat.add_comm]
  rw [e]
  exact arith1 _ _ _ _ hl (hz b)

theorem Nn_le (b : Bool) {N : Nat} (h : 0 < N) : Nn b N ≤ 26 * lg N + 13 := by
  rw [Nn_eq b h]
  have h1 : 10 * pc N ≤ 10 * (lg N + 1) := Nat.mul_le_mul_left 10 (pc_le N)
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left h1 _) 3) (Nat.le_of_eq ?_)
  exact Int.ofNat.inj (ringR intCR (envR (0:Int) [(lg N:Int)])
    (.add (.add (.mul (.c 16) (.v 0)) (.mul (.c 10) (.add (.v 0) (.c 1)))) (.c 3))
    (.add (.mul (.c 26) (.v 0)) (.c 13)) (by decide +kernel))

end Spectrum
