import Radix.Force
import NatCore
set_option genInjectivity false
set_option genCtorIdx false
namespace Radix
open LiftP DesignKit

def ptN (p B : Nat) (i : Nat) : V3 Int := ptB B (cv B (digits B p) p) i

def cfg (p B : Nat) : Cfg := cfgOf p (2 * B + 6 + digits B p) (ptN p B)

theorem cfg_n (p B : Nat) : (cfg p B).n = 2 * B + 6 + digits B p := rfl

section
variable {p f t : Nat} {b : Nat → Nat} (g : Good p f t b)
include g

theorem Good.top_val : aI b t = (p : Int) ∨ aI b t = -(p : Int) := by
  cases ho : oddB t with
  | true => exact .inl (by rw [aI_odd ho, g.ch.top])
  | false => exact .inr (by rw [aI_even ho, g.ch.top])

theorem Good.force {R : Type} {S : CR R} (W : Res S) {P0 : Nat → V3 R} (hP0 : SRW W (cfgB p (f+2) t b) P0) :
    W.Z (S.ofInt (p : Int)) := by
  have oP : ∀ i, i ≤ f+2 → (Nm.P i).ok (f+2) t := fun _ h => h
  have oQ1 : (Nm.Q 1).ok (f+2) t := Nat.le_add_left 1 (f+1)
  obtain ⟨M, hM, q0, q1, q2, q3⟩ := frame_norm W (P0 (Nm.H.idx (f+2))) (P0 (Nm.V.idx (f+2)))
    (P0 ((Nm.P 0).idx (f+2))) (P0 ((Nm.Q 1).idx (f+2)))
    (g.nonW W hP0 trivial trivial (oP 0 (Nat.zero_le _)) g.nz1)
    (g.nonW W hP0 oQ1 trivial (oP 0 (Nat.zero_le _)) g.nz1)
    (g.nonW W hP0 trivial oQ1 (oP 0 (Nat.zero_le _)) g.nz1)
    (g.nonW W hP0 trivial trivial oQ1 g.nz1)
  let P := fun i => mulMV S.op M (P0 i)
  have hP : SRW W (cfgB p (f+2) t b) P := hP0.mat M hM
  have fH : Fix W (f+2) b P .H := q0
  have fV : Fix W (f+2) b P .V := q1
  have fP0 : Fix W (f+2) b P (.P 0) := q2
  have fQ1 : Fix W (f+2) b P (.Q 1) := q3
  have hPQ := g.fPQ W hP fH fV fP0 fQ1
  have hMj := g.fM W hP fH fV fP0 fQ1
  have hZ := g.fZ W hP fH fV fP0 fQ1
  have hom := ofInt_hom S

  have hBB : ¬ W.Z (S.ofInt (((f+2 : Nat) : Int) * ((f+2 : Nat) : Int) - 1)) := by
    have e : det3 intCR.op (co (f+2) b (.M 1)) (co (f+2) b (.M 0)) (co (f+2) b .H)
        = ((f+2 : Nat) : Int) * ((f+2 : Nat) : Int) - 1 := by
      rw [co_Mo rfl, g.co_M0]
      exact ringR intCR (envR (0 : Int) [((f+2 : Nat) : Int), aI b 1]) (d3 (xMo (E.v 1)) (xMe 0) xH)
        (E.v 0 * E.v 0 - 1) (by decide +kernel)
    have h1 := g.nonW W hP (x := .M 1) (y := .M 0) (z := .H) g.two_le g.tpos trivial (nzd e g.nzBB)
    have h2 := Res.PEq_detU W (hMj 1 g.two_le) (hMj 0 g.tpos) fH h1
    rw [← phi_det, e] at h2
    exact h2

  have fin : ∀ D : Int, W.Z (S.ofInt D) →
      (D = (((f+2 : Nat) : Int) * ((f+2 : Nat) : Int) - 1) * aI b t ∨
       D = -((((f+2 : Nat) : Int) * ((f+2 : Nat) : Int) - 1) * aI b t)) → W.Z (S.ofInt (p : Int)) := by
    have h1 : W.Z (S.ofInt ((((f+2 : Nat) : Int) * ((f+2 : Nat) : Int) - 1) * aI b t)) → W.Z (S.ofInt (p : Int)) := by
      intro h
      rw [show S.ofInt ((((f+2 : Nat) : Int) * ((f+2 : Nat) : Int) - 1) * aI b t) = S.mul _ _ from S.ofInt_mul _ _] at h
      have h2 := W.Z_cancel hBB h
      cases g.top_val with
      | inl e => rw [e] at h2; exact h2
      | inr e =>
        rw [e, S.ofInt_neg] at h2
        have h3 := W.Zneg h2
        have e3 : S.op.neg (S.neg (S.ofInt (p : Int))) = S.ofInt (p : Int) := by
          show S.neg (S.neg _) = _
          rw [← S.ofInt_neg, ← S.ofInt_neg, show - -(p : Int) = (p : Int) from Int.neg_neg _]
        rw [e3] at h3; exact h3
    intro D hD hc
    cases hc with
    | inl e => rw [e] at hD; exact h1 hD
    | inr e =>
      rw [e, S.ofInt_neg] at hD
      have h3 := W.Zneg hD
      have e3 : S.op.neg (S.neg (S.ofInt ((((f+2 : Nat) : Int) * ((f+2 : Nat) : Int) - 1) * aI b t)))
          = S.ofInt ((((f+2 : Nat) : Int) * ((f+2 : Nat) : Int) - 1) * aI b t) := by
        show S.neg (S.neg _) = _
        rw [← S.ofInt_neg, ← S.ofInt_neg, show ∀ x : Int, - -x = x from fun x => Int.neg_neg x]
      rw [e3] at h3; exact h1 h3
  obtain ⟨s, hs⟩ := Nat.le.dest g.two_le
  have hs' : (s + 1) + 1 = t := by rw [← hs]; exact Nat.add_comm s 2
  have hst : s + 1 < t := by rw [← hs']; exact Nat.lt_succ_self _
  have cgtop : Cg p (aI b t) 0 := by
    cases g.top_val with
    | inl e => rw [e]; exact cg_of_dvd ⟨1, (Nat.mul_one p).symm⟩
    | inr e =>
      rw [e]
      exact Res.Zneg (resP p g.hp) (show (resP p g.hp).Z (p : Int) from cg_of_dvd ⟨1, (Nat.mul_one p).symm⟩)
  obtain ⟨d, hd, e⟩ := g.aI_succ hst
  rw [hs'] at e
  let ρ := envR (0 : Int) [((f+2 : Nat) : Int), aI b (s+1), (d : Int)]
  cases ho : oddB (s+1) with
  | false =>
    have eD : det3 intCR.op (co (f+2) b (.M (s+1))) (co (f+2) b (.P d)) (co (f+2) b .Z)
        = (((f+2 : Nat) : Int) * ((f+2 : Nat) : Int) - 1) * aI b t := by
      rw [co_Me ho, e]
      exact ringR intCR ρ (d3 (xMe (E.v 1)) (xP (E.v 2)) xZ) ((E.v 0 * E.v 0 - 1) * nx (E.v 1) (E.v 2)) (by decide +kernel)
    have z1 := g.colW W hP (x := .M (s+1)) (y := .P d) (z := .Z) hst hd trivial (ne_rk rfl) (ne_rk rfl) (ne_rk rfl)
      (cg_eq0 eD.symm (cg_zero_mul _ cgtop))
    have z2 := Res.PEq_detZ W (hMj (s+1) hst) (hPQ d hd).1 hZ z1
    rw [← phi_det] at z2
    exact fin _ z2 (.inl eD)
  | true =>
    have eD : det3 intCR.op (co (f+2) b (.M (s+1))) (co (f+2) b (.Q d)) (co (f+2) b (.M 0))
        = -((((f+2 : Nat) : Int) * ((f+2 : Nat) : Int) - 1) * aI b t) := by
      rw [co_Mo ho, g.co_M0, e]
      exact ringR intCR ρ (d3 (xMo (E.v 1)) (xQ (E.v 2)) (xMe 0)) (-((E.v 0 * E.v 0 - 1) * nx (E.v 1) (E.v 2))) (by decide +kernel)
    have hc : Cg p (det3 intCR.op (co (f+2) b (.M (s+1))) (co (f+2) b (.Q d)) (co (f+2) b (.M 0))) 0 := by
      rw [eD]; exact Res.Zneg (resP p g.hp) (cg_zero_mul _ cgtop)
    have z1 := g.colW W hP (x := .M (s+1)) (y := .Q d) (z := .M 0) hst hd g.tpos (ne_rk rfl)
      (ne_no (fun e => Nat.noConfusion e)) (ne_rk rfl) hc
    have z2 := Res.PEq_detZ W (hMj (s+1) hst) (hPQ d hd).2 (hMj 0 g.tpos) z1
    rw [← phi_det] at z2
    exact fin _ z2 (.inr eD)

end

theorem good_of {p B : Nat} (hp : IsPrime p) (hB : 2 ≤ B) (hBp : B + 2 ≤ p) :
    ∃ f, B = f + 2 ∧ Good p f (digits B p) (cv B (digits B p) p) := by
  obtain ⟨f, hf⟩ := Nat.le.dest hB
  have e : B = f + 2 := by rw [← hf]; exact Nat.add_comm 2 f
  refine ⟨f, e, ?_⟩
  subst e
  exact ⟨hp, hBp, chain_digits f (Nat.le_of_succ_le hp.1)⟩

section
variable {p B : Nat} (hp : IsPrime p) (hB : 2 ≤ B) (hBp : B + 2 ≤ p)
include hp hB hBp

theorem cfg_SRp : SRp p (cfg p B) (ptN p B) := by
  obtain ⟨f, e, g⟩ := good_of hp hB hBp
  subst e; exact g.srp

theorem cfg_onLine {i j k : Nat} (hT : Tri (cfg p B) i j k) :
    OnLine (cfg p B) i j k ↔ (p : Int) ∣ det3Z (ptN p B i) (ptN p B j) (ptN p B k) := by
  obtain ⟨f, e, g⟩ := good_of hp hB hBp
  subst e; exact g.on_iff hT

theorem cfg_distinct : Distinct p (cfg p B).n (ptN p B) := by
  obtain ⟨f, e, g⟩ := good_of hp hB hBp
  subst e; exact g.dist

theorem cfg_simple : Simple (cfg p B) := by
  obtain ⟨f, e, g⟩ := good_of hp hB hBp
  subst e; exact g.simple

theorem cfg_forces {K : Type} (F : DField K) {P : Nat → V3 K} (h : SRK F (cfg p B) P) :
    F.ofInt (p : Int) = F.zero := by
  obtain ⟨f, e, g⟩ := good_of hp hB hBp
  subst e; exact g.force F.res h.srw

theorem cfg_empty0 : Empty0 (cfg p B) := by
  intro K F h0 P hP
  refine h0 (p : Int) (fun e => ?_) (cfg_forces hp hB hBp F hP)
  have e' : p = 0 := Int.ofNat.inj e
  have h2 := hp.1
  rw [e'] at h2; exact absurd h2 (Nat.not_succ_le_zero 1)

theorem cfg_only {l : Nat} (hl : IsPrime l) {P : Nat → V3 Int} (h : SRp l (cfg p B) P) : l = p := by
  obtain ⟨f, e, g⟩ := good_of hp hB hBp
  subst e
  have h1 : Cg l (p : Int) 0 := g.force (resP l hl) (h.srw hl)
  have h2 : l ∣ p := dvd_of_cg h1
  cases hp.2 l h2 with
  | inl e => rw [e] at hl; exact absurd hl.1 (Nat.lt_irrefl 1)
  | inr e => exact e

theorem cfg_real_iff {K : Type} (F : DField K) :
    (∃ P, SRK F (cfg p B) P) ↔ F.ofInt (p : Int) = F.zero := by
  constructor
  · intro ⟨P, h⟩; exact cfg_forces hp hB hBp F h
  · intro h
    refine ⟨fun i => phi F.toCR (ptN p B i), fun i j k hT => ?_⟩
    have hs := cfg_SRp hp hB hBp i j k hT
    rw [det3Z_eq] at hs
    rw [← phi_det]
    refine ⟨fun ho => ?_, fun ho hz => ?_⟩
    · obtain ⟨c, hc⟩ := hs.1 ho
      rw [hc, F.ofInt_mul, h, F.toCR.zero_mul]
    · have hu : ¬ Cg p (det3 intCR.op (ptN p B i) (ptN p B j) (ptN p B k)) 0 := fun h' => hs.2 ho (cg_zero_iff_r h')
      obtain ⟨c, z, hc⟩ := resP_inv hp _ hu
      rw [zsub0] at hc
      have e1 : (1 : Int) = det3 intCR.op (ptN p B i) (ptN p B j) (ptN p B k) * c + -((p : Int) * z) := by
        rw [← hc]
        exact ring1 (det3 intCR.op (ptN p B i) (ptN p B j) (ptN p B k) * c) (fun _ => 1) (fun x => x + -(x - 1)) rfl
      have e2 := congrArg F.ofInt e1
      rw [F.ofInt_add, F.ofInt_neg, F.ofInt_mul, F.ofInt_mul, hz, h, F.toCR.zero_mul, F.toCR.zero_mul,
        F.ofInt_one, F.toCR.add_neg] at e2
      exact F.one_ne e2

theorem cfg_q44 : Q44S p (cfg p B) :=
  ⟨cfg_simple hp hB hBp, cfg_empty0 hp hB hBp, _, cfg_SRp hp hB hBp⟩

end

theorem cfg_distinct_iff {p B : Nat} (hp : IsPrime p) (hB : 2 ≤ B) :
    Distinct p (cfg p B).n (ptN p B) ↔ B + 2 ≤ p := by
  constructor
  · intro h
    cases Nat.lt_or_ge p (B + 2) with
    | inr h' => exact h'
    | inl h' =>
      obtain ⟨f, hf⟩ := Nat.le.dest hB
      have e : B = f + 2 := by rw [← hf]; exact Nat.add_comm 2 f
      subst e
      refine absurd h (dist_small hp (fun e => ?_) (Nat.le_of_lt_succ h') _)
      cases Nat.lt_or_ge (digits (f+2) p) 2 with
      | inr h2 => exact h2
      | inl h2 =>
        have h3 := digits_lt hB p
        have h4 := pow_mono (B := f+2) (Nat.succ_pos _) 1 (Nat.le_of_lt_succ h2)
        have h5 : p < (f+2)^1 := Nat.lt_of_lt_of_le h3 h4
        have h6 : (f+2)^1 = f+2 := by show 1 * (f+2) = f+2; exact Nat.one_mul _
        rw [h6, e] at h5
        exact absurd h5 (Nat.not_lt_of_le (Nat.le_succ _))
  · exact cfg_distinct hp hB

theorem cfg_boundary {p B : Nat} (hp : IsPrime p) (hB : 2 ≤ B) :
    (Simple (cfg p B) ∧ SRp p (cfg p B) (ptN p B)) ↔ B + 2 ≤ p :=
  ⟨fun h => (cfg_distinct_iff hp hB).1 (h.1.distinct hp h.2),
   fun h => ⟨cfg_simple hp hB h, cfg_SRp hp hB h⟩⟩

theorem cfg_count {p B : Nat} (hB : 2 ≤ B) (hp : 1 ≤ p) :
    ∃ k, (cfg p B).n = 2 * B + 7 + k ∧ B^k ≤ p ∧ p < B^(k+1) := by
  obtain ⟨k, e, h1, h2⟩ := digits_succ hB hp
  refine ⟨k, ?_, h1, h2⟩
  show 2 * B + 6 + digits B p = _
  rw [e]
  generalize 2 * B = x
  show x + 6 + (k + 1) = x + 7 + k
  nring [x, k]

end Radix
