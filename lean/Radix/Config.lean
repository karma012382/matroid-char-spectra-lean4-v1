import Radix.Names
set_option genInjectivity false
set_option genCtorIdx false
namespace Radix
open LiftP DesignKit

section
variable {p f t : Nat} {b : Nat → Nat} (g : Good p f t b)
include g

theorem Good.zc {i j : Nat} (hi : i < 2 * (f+2) + 6 + t) (hj : j < 2 * (f+2) + 6 + t) (hij : i ≠ j) :
    ¬ ZC p (ptB (f+2) b i) (ptB (f+2) b j) := by
  obtain ⟨oi, ei⟩ := nm_ok hi
  obtain ⟨oj, ej⟩ := nm_ok hj
  exact g.co_ne oi oj (fun e => hij (by rw [← ei, ← ej, e]))

theorem Good.dist : Distinct p (2 * (f+2) + 6 + t) (ptB (f+2) b) :=
  Distinct.of_ZC g.hp (fun _ _ hi hj hij => g.zc hi hj hij)

theorem Good.on_iff {i j k : Nat} (hT : Tri (cfgB p (f+2) t b) i j k) :
    OnLine (cfgB p (f+2) t b) i j k ↔
      (p : Int) ∣ det3Z (ptB (f+2) b i) (ptB (f+2) b j) (ptB (f+2) b k) :=
  onLine_iff g.hp (fun _ _ hi hj hij => g.zc hi hj hij) hT

theorem Good.srp : SRp p (cfgB p (f+2) t b) (ptB (f+2) b) :=
  cfgOf_SRp g.hp (fun _ _ hi hj hij => g.zc hi hj hij)

omit g in
theorem tri_nm {x y z : Nm} (hx : x.ok (f+2) t) (hy : y.ok (f+2) t) (hz : z.ok (f+2) t)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Tri (cfgB p (f+2) t b) (x.idx (f+2)) (y.idx (f+2)) (z.idx (f+2)) :=
  ⟨idx_lt hx, idx_lt hy, idx_lt hz, idx_ne hx hy hxy, idx_ne hx hz hxz, idx_ne hy hz hyz⟩

theorem Good.on_nm {x y z : Nm} (hx : x.ok (f+2) t) (hy : y.ok (f+2) t) (hz : z.ok (f+2) t)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    OnLine (cfgB p (f+2) t b) (x.idx (f+2)) (y.idx (f+2)) (z.idx (f+2)) ↔
      Cg p (det3 intCR.op (co (f+2) b x) (co (f+2) b y) (co (f+2) b z)) 0 := by
  have h := g.on_iff (tri_nm hx hy hz hxy hxz hyz)
  rw [pt_idx hx, pt_idx hy, pt_idx hz, det3Z_eq] at h
  exact ⟨fun h' => cg_zero_iff_l (h.1 h'), fun h' => h.2 (cg_zero_iff_r h')⟩

theorem Good.simple : Simple (cfgB p (f+2) t b) := by
  intro i j hi hj hij
  obtain ⟨oi, ei⟩ := nm_ok hi
  obtain ⟨oj, ej⟩ := nm_ok hj
  have hne : nmOf (f+2) i ≠ nmOf (f+2) j := fun e => hij (by rw [← ei, ← ej, e])
  have hz := g.co_ne oi oj hne
  let W := resP p g.hp

  have key : ∀ z : Nm, z.ok (f+2) t →
      ¬ Cg p (det3 intCR.op (co (f+2) b (nmOf (f+2) i)) (co (f+2) b (nmOf (f+2) j)) (co (f+2) b z)) 0 →
      ∃ k, Tri (cfgB p (f+2) t b) i j k ∧ ¬ OnLine (cfgB p (f+2) t b) i j k := by
    intro z hzo hd
    have h1 : nmOf (f+2) i ≠ z := fun e => hd (by rw [← e, det_rep1]; exact cg0 p)
    have h2 : nmOf (f+2) j ≠ z := fun e => hd (by rw [← e, det_rep2]; exact cg0 p)
    have hT := tri_nm (p := p) (b := b) oi oj hzo hne h1 h2
    have hO := g.on_nm oi oj hzo hne h1 h2
    rw [ei, ej] at hT hO
    exact ⟨_, hT, fun h => hd (hO.1 h)⟩
  have dx : ∀ u v : V3 Int, det3 intCR.op u v ⟨1, 0, 0⟩ = (crI u v).x := fun u v =>
    ringR intCR (envV intCR [u, v]) (det3 eop (vE 0) (vE 1) ⟨1, 0, 0⟩) (cross eop (vE 0) (vE 1)).x (by decide +kernel)
  have dy : ∀ u v : V3 Int, det3 intCR.op u v ⟨0, 1, 0⟩ = (crI u v).y := fun u v =>
    ringR intCR (envV intCR [u, v]) (det3 eop (vE 0) (vE 1) ⟨0, 1, 0⟩) (cross eop (vE 0) (vE 1)).y (by decide +kernel)
  have dz : ∀ u v : V3 Int, det3 intCR.op u v ⟨0, 0, 1⟩ = (crI u v).z := fun u v =>
    ringR intCR (envV intCR [u, v]) (det3 eop (vE 0) (vE 1) ⟨0, 0, 1⟩) (cross eop (vE 0) (vE 1)).z (by decide +kernel)
  cases W.Zem (crI (co (f+2) b (nmOf (f+2) i)) (co (f+2) b (nmOf (f+2) j))).x with
  | inr h => exact key .H trivial (fun h' => h (cg_eq0 (dx _ _) h'))
  | inl hx =>
    cases W.Zem (crI (co (f+2) b (nmOf (f+2) i)) (co (f+2) b (nmOf (f+2) j))).y with
    | inr h => exact key .V trivial (fun h' => h (cg_eq0 (dy _ _) h'))
    | inl hy =>
      cases W.Zem (crI (co (f+2) b (nmOf (f+2) i)) (co (f+2) b (nmOf (f+2) j))).z with
      | inr h => exact key (.P 0) (Nat.zero_le _) (fun h' => h (cg_eq0 (dz _ _) h'))
      | inl hz' => exact absurd ⟨hx, hy, hz'⟩ hz

end

theorem PEqp_of_eq {p : Nat} (hp : IsPrime p) {u v : V3 Int} (hx : Cg p u.x v.x) (hy : Cg p u.y v.y) (hz : Cg p u.z v.z) :
    PEqp p u v := by
  have hd : ∀ {a c : Int}, Cg p a c → (p : Int) ∣ (1 * a - 1 * c) := by
    intro a c h
    obtain ⟨z, hz⟩ := h
    exact ⟨z, by rw [← hz, Int.one_mul, Int.one_mul]⟩
  exact ⟨1, 1, fun h => resP_one hp (cg_zero_iff_l h), fun h => resP_one hp (cg_zero_iff_l h), hd hx, hd hy, hd hz⟩

theorem dist_small {p f t : Nat} (hp : IsPrime p) (ht : p = f + 3 → 2 ≤ t) (h : p ≤ f + 3) (b : Nat → Nat) :
    ¬ Distinct p (2 * (f+2) + 6 + t) (ptB (f+2) b) := by
  intro hd
  have hp2 : 2 ≤ p := hp.1
  cases Nat.lt_or_ge p (f+3) with
  | inl h1 =>
    have o0 : (Nm.P 0).ok (f+2) t := Nat.zero_le _
    have o1 : (Nm.P p).ok (f+2) t := Nat.le_of_lt_succ h1
    have hne : Nm.P 0 ≠ Nm.P p := fun e => by
      have e' := congrArg (Nm.idx (f+2)) e
      have e2 : 0 + 4 = p + 4 := e'
      have e3 : p = 0 := (ZN.add_right_cancel e2).symm
      rw [e3] at hp2; exact absurd hp2 (Nat.not_le_of_gt (Nat.succ_pos 1))
    apply hd _ _ (idx_lt o0) (idx_lt o1) (idx_ne o0 o1 hne)
    rw [pt_idx o0, pt_idx o1]
    exact PEqp_of_eq hp (Cg.symm (cg_of_dvd ⟨1, (Nat.mul_one p).symm⟩)) (Cg.refl _ _) (Cg.refl _ _)
  | inr h1 =>
    have e : p = f + 3 := Nat.le_antisymm h h1
    have o0 : Nm.Z.ok (f+2) t := trivial
    have o1 : (Nm.M 1).ok (f+2) t := ht e
    have hne : Nm.Z ≠ Nm.M 1 := fun e => absurd (congrArg Nm.rk e) (by decide)
    apply hd _ _ (idx_lt o0) (idx_lt o1) (idx_ne o0 o1 hne)
    rw [pt_idx o0, pt_idx o1]
    refine PEqp_of_eq hp (Cg.symm ?_) (Cg.refl _ _) (Cg.refl _ _)
    show Cg p ((((f+2 : Nat) : Int) * ((f+2 : Nat) : Int) - 1) * aI b 1) 0
    rw [zmul_comm]
    apply cg_zero_mul
    refine ⟨((f+1 : Nat) : Int), ?_⟩
    rw [e]
    exact ring1 (f : Int) (fun f => (f + 2) * (f + 2) - 1 - 0) (fun f => (f + 3) * (f + 1)) rfl

end Radix
