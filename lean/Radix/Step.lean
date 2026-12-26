import Radix.Config
set_option genInjectivity false
set_option genCtorIdx false
namespace Radix
open LiftP DesignKit

section
variable {R : Type} (S : CR R)

def phi (v : V3 Int) : V3 R := mapV S.ofInt v

theorem ofInt_hom : IsHom intCR.op S.op S.ofInt := ⟨S.ofInt_add, S.ofInt_mul, S.ofInt_neg⟩

theorem phi_det (u v w : V3 Int) :
    S.ofInt (det3 intCR.op u v w) = det3 S.op (phi S u) (phi S v) (phi S w) := (ofInt_hom S).det3 u v w

noncomputable def evV (ρ : Nat → R) (u : V3 E) : V3 R := ⟨E.evR S ρ u.x, E.evR S ρ u.y, E.evR S ρ u.z⟩

theorem ringV (ρ : Nat → R) (u v : V3 E)
    (h : (zeroP (E.sub u.x v.x).norm && (zeroP (E.sub u.y v.y).norm && zeroP (E.sub u.z v.z).norm)) = true) :
    evV S ρ u = evV S ρ v :=
  have h1 := andT h
  have h2 := andT h1.2
  V3.ext' (ringR S ρ u.x v.x h1.1) (ringR S ρ u.y v.y h2.1) (ringR S ρ u.z v.z h2.2)
end

section
variable {p f t : Nat} {b : Nat → Nat} (g : Good p f t b)
variable {R : Type} {S : CR R} (W : Res S) {P : Nat → V3 R} (hP : SRW W (cfgB p (f+2) t b) P)
include g hP

theorem Good.nonW {x y z : Nm} (hx : x.ok (f+2) t) (hy : y.ok (f+2) t) (hz : z.ok (f+2) t)
    (hd : ¬ Cg p (det3 intCR.op (co (f+2) b x) (co (f+2) b y) (co (f+2) b z)) 0) :
    ¬ W.Z (det3 S.op (P (x.idx (f+2))) (P (y.idx (f+2))) (P (z.idx (f+2)))) := by
  have h1 : x ≠ y := fun e => hd (by rw [← e, det_rep3]; exact cg0 p)
  have h2 : x ≠ z := fun e => hd (by rw [← e, det_rep1]; exact cg0 p)
  have h3 : y ≠ z := fun e => hd (by rw [← e, det_rep2]; exact cg0 p)
  have hT := tri_nm (p := p) (b := b) hx hy hz h1 h2 h3
  exact (hP _ _ _ hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1 hT.2.2.2.2.1 hT.2.2.2.2.2).2
    (colB_false (fun h => hd ((g.on_nm hx hy hz h1 h2 h3).1 h)))

theorem Good.colW {x y z : Nm} (hx : x.ok (f+2) t) (hy : y.ok (f+2) t) (hz : z.ok (f+2) t)
    (h1 : x ≠ y) (h2 : x ≠ z) (h3 : y ≠ z)
    (hd : Cg p (det3 intCR.op (co (f+2) b x) (co (f+2) b y) (co (f+2) b z)) 0) :
    W.Z (det3 S.op (P (x.idx (f+2))) (P (y.idx (f+2))) (P (z.idx (f+2)))) := by
  have hT := tri_nm (p := p) (b := b) hx hy hz h1 h2 h3
  exact (hP _ _ _ hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1 hT.2.2.2.2.1 hT.2.2.2.2.2).1
    (colB_of_on ((g.on_nm hx hy hz h1 h2 h3).2 hd))

def Fix {R : Type} {S : CR R} (W : Res S) (B : Nat) (b : Nat → Nat) (P : Nat → V3 R) (x : Nm) : Prop :=
  W.PEq (phi S (co B b x)) (P (x.idx B))

theorem Good.step {a b' c d e i : Nm} (oa : a.ok (f+2) t) (ob : b'.ok (f+2) t) (oc : c.ok (f+2) t)
    (od : d.ok (f+2) t) (oe : e.ok (f+2) t) (oi : i.ok (f+2) t)
    (ha : Fix W (f+2) b P a) (hb : Fix W (f+2) b P b') (hc : Fix W (f+2) b P c) (hd : Fix W (f+2) b P d)
    (he : Fix W (f+2) b P e)
    (n1 : a ≠ b') (n2 : a ≠ i) (n3 : b' ≠ i) (n4 : c ≠ d) (n5 : c ≠ i) (n6 : d ≠ i)
    (c3 : ¬ Cg p (det3 intCR.op (co (f+2) b c) (co (f+2) b d) (co (f+2) b e)) 0)
    (c4 : ¬ Cg p (det3 intCR.op (co (f+2) b i) (co (f+2) b c) (co (f+2) b e)) 0)
    (c5 : ¬ Cg p (det3 intCR.op (co (f+2) b a) (co (f+2) b b') (co (f+2) b d)) 0 ∨
      ¬ Cg p (det3 intCR.op (co (f+2) b a) (co (f+2) b b') (co (f+2) b c)) 0)
    (c1 : det3 intCR.op (co (f+2) b a) (co (f+2) b b') (co (f+2) b i) = 0)
    (c2 : det3 intCR.op (co (f+2) b c) (co (f+2) b d) (co (f+2) b i) = 0)
    (k : Int)
    (hk : crI (crI (co (f+2) b a) (co (f+2) b b')) (crI (co (f+2) b c) (co (f+2) b d))
      = smul intCR.op k (co (f+2) b i)) :
    Fix W (f+2) b P i := by
  have z1 := g.colW W hP oa ob oi n1 n2 n3 (cg_eq0 c1.symm (cg0 p))
  have z2 := g.colW W hP oc od oi n4 n5 n6 (cg_eq0 c2.symm (cg0 p))
  have u3 := g.nonW W hP oc od oe c3
  have u4 := g.nonW W hP oi oc oe c4
  have u5 : ¬ W.Z (det3 S.op (P (a.idx (f+2))) (P (b'.idx (f+2))) (P (d.idx (f+2)))) ∨
      ¬ W.Z (det3 S.op (P (a.idx (f+2))) (P (b'.idx (f+2))) (P (c.idx (f+2)))) :=
    match c5 with
    | .inl h => .inl (g.nonW W hP oa ob od h)
    | .inr h => .inr (g.nonW W hP oa ob oc h)
  have h := Res.int_step W ha hb hc hd he z1 z2 u3 u4 u5
  have hom := ofInt_hom S
  have e1 : cross S.op (cross S.op (phi S (co (f+2) b a)) (phi S (co (f+2) b b')))
      (cross S.op (phi S (co (f+2) b c)) (phi S (co (f+2) b d))) = smul S.op (S.ofInt k) (phi S (co (f+2) b i)) := by
    have e2 := congrArg (mapV S.ofInt) hk
    rw [hom.smul] at e2
    have e3 : mapV S.ofInt (crI (crI (co (f+2) b a) (co (f+2) b b')) (crI (co (f+2) b c) (co (f+2) b d)))
        = cross S.op (cross S.op (phi S (co (f+2) b a)) (phi S (co (f+2) b b')))
          (cross S.op (phi S (co (f+2) b c)) (phi S (co (f+2) b d))) := by
      show mapV S.ofInt (cross intCR.op (cross intCR.op _ _) (cross intCR.op _ _)) = _
      rw [hom.cross, hom.cross, hom.cross]; rfl
    rw [← e3]; exact e2
  rw [e1] at h

  have hkU : ¬ W.Z (S.ofInt k) := by
    intro hz
    have hr := Res.PEq.rfl' W (P (c.idx (f+2)))
    have hs := Res.PEq.rfl' W (P (e.idx (f+2)))
    exact u4 (Res.PEq_detZ W (Res.PEq.symm W h) hr hs
      (Res.Z_det1 W ⟨W.Zmul' _ hz, W.Zmul' _ hz, W.Zmul' _ hz⟩ _ _))
  exact Res.PEq.trans W (Res.PEq.symm W (Res.PEq.of_smul W hkU _)) h

end
end Radix
