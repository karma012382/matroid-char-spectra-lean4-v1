import LiftP.Vec
set_option genInjectivity false
set_option genCtorIdx false
namespace LiftP
open DesignKit

structure Res {R : Type} (S : CR R) where
  Z : R → Prop
  Z0 : Z S.zero
  Zadd : ∀ a b, Z a → Z b → Z (S.add a b)
  Zmul : ∀ a b, Z a → Z (S.mul b a)
  Zprime : ∀ a b, Z (S.mul a b) → Z a ∨ Z b
  Zem : ∀ a, Z a ∨ ¬ Z a
  Zinv : ∀ a, ¬ Z a → ∃ b, Z (S.op.sub (S.mul a b) S.one)
  Z1 : ¬ Z S.one

section
variable {R : Type} {S : CR R} (W : Res S)

theorem r_symm (a b : R) : S.op.sub b a = S.op.neg (S.op.sub a b) :=
  ringR S (envR S.zero [a, b]) (eop.sub (.v 1) (.v 0)) (eop.neg (eop.sub (.v 0) (.v 1))) (by decide +kernel)
theorem r_trans (a b c : R) : S.op.sub a c = S.op.add (S.op.sub a b) (S.op.sub b c) :=
  ringR S (envR S.zero [a, b, c]) (eop.sub (.v 0) (.v 2)) (eop.add (eop.sub (.v 0) (.v 1)) (eop.sub (.v 1) (.v 2))) (by decide +kernel)
theorem r_add (a b c d : R) :
    S.op.sub (S.op.add a c) (S.op.add b d) = S.op.add (S.op.sub a b) (S.op.sub c d) :=
  ringR S (envR S.zero [a, b, c, d]) (eop.sub (eop.add (.v 0) (.v 2)) (eop.add (.v 1) (.v 3)))
    (eop.add (eop.sub (.v 0) (.v 1)) (eop.sub (.v 2) (.v 3))) (by decide +kernel)
theorem r_mul (a b c d : R) :
    S.op.sub (S.op.mul a c) (S.op.mul b d) = S.op.add (S.op.mul (S.op.sub a b) c) (S.op.mul b (S.op.sub c d)) :=
  ringR S (envR S.zero [a, b, c, d]) (eop.sub (eop.mul (.v 0) (.v 2)) (eop.mul (.v 1) (.v 3)))
    (eop.add (eop.mul (eop.sub (.v 0) (.v 1)) (.v 2)) (eop.mul (.v 1) (eop.sub (.v 2) (.v 3)))) (by decide +kernel)
theorem r_neg (a b : R) : S.op.sub (S.op.neg a) (S.op.neg b) = S.op.neg (S.op.sub a b) :=
  ringR S (envR S.zero [a, b]) (eop.sub (eop.neg (.v 0)) (eop.neg (.v 1))) (eop.neg (eop.sub (.v 0) (.v 1))) (by decide +kernel)
theorem r_negmul (a : R) : S.op.neg a = S.op.mul a (S.op.neg S.one) := by
  apply Eq.symm; apply S.neg_unique
  show S.add a (S.mul a (S.neg S.one)) = S.zero
  rw [← S.mul_one a, S.mul_assoc, S.one_mul, ← S.mul_add, S.add_neg, S.mul_zero]
theorem r_subzero (a : R) : S.op.sub a S.zero = a := by
  show S.add a (S.neg S.zero) = a
  rw [S.neg_zero, S.add_zero]

theorem Res.Zmul' {a : R} (b : R) (h : W.Z a) : W.Z (S.mul a b) := by
  rw [S.mul_comm]; exact W.Zmul a b h
theorem Res.Zneg {a : R} (h : W.Z a) : W.Z (S.op.neg a) := by
  rw [r_negmul]; exact W.Zmul' _ h
theorem Res.Zsub {a b : R} (ha : W.Z a) (hb : W.Z b) : W.Z (S.op.sub a b) :=
  W.Zadd _ _ ha (W.Zneg hb)
theorem Res.Zeq {a b : R} (e : a = b) (h : W.Z b) : W.Z a := by rw [e]; exact h
theorem Res.U_mul {a b : R} (ha : ¬ W.Z a) (hb : ¬ W.Z b) : ¬ W.Z (S.mul a b) := fun h =>
  (W.Zprime a b h).elim ha hb
theorem Res.U_of_mul_l {a b : R} (h : ¬ W.Z (S.mul a b)) : ¬ W.Z a := fun ha => h (W.Zmul' b ha)
theorem Res.Z_cancel {a b : R} (ha : ¬ W.Z a) (h : W.Z (S.mul a b)) : W.Z b :=
  (W.Zprime a b h).elim (fun h' => absurd h' ha) id
theorem Res.U_neg {a : R} (h : ¬ W.Z a) : ¬ W.Z (S.op.neg a) := fun h' =>
  h (W.Zeq (S.neg_neg a).symm (W.Zneg h'))

def Res.Cg (a b : R) : Prop := W.Z (S.op.sub a b)

theorem Res.Cg.rfl' (a : R) : W.Cg a a := by
  show W.Z (S.add a (S.neg a)); rw [S.add_neg]; exact W.Z0
theorem Res.Cg.of_eq {a b : R} (e : a = b) : W.Cg a b := by rw [e]; exact Res.Cg.rfl' W b
theorem Res.Cg.symm {a b : R} (h : W.Cg a b) : W.Cg b a := by
  unfold Res.Cg; rw [r_symm]; exact W.Zneg h
theorem Res.Cg.trans {a b c : R} (h : W.Cg a b) (h' : W.Cg b c) : W.Cg a c := by
  unfold Res.Cg; rw [r_trans a b c]; exact W.Zadd _ _ h h'
theorem Res.Cg.add {a b c d : R} (h : W.Cg a b) (h' : W.Cg c d) : W.Cg (S.add a c) (S.add b d) := by
  unfold Res.Cg; rw [show S.add a c = S.op.add a c from rfl, show S.add b d = S.op.add b d from rfl, r_add]
  exact W.Zadd _ _ h h'
theorem Res.Cg.mul {a b c d : R} (h : W.Cg a b) (h' : W.Cg c d) : W.Cg (S.mul a c) (S.mul b d) := by
  unfold Res.Cg; rw [show S.mul a c = S.op.mul a c from rfl, show S.mul b d = S.op.mul b d from rfl, r_mul]
  exact W.Zadd _ _ (W.Zmul' _ h) (W.Zmul _ _ h')
theorem Res.Cg.neg {a b : R} (h : W.Cg a b) : W.Cg (S.neg a) (S.neg b) := by
  unfold Res.Cg; rw [show S.neg a = S.op.neg a from rfl, show S.neg b = S.op.neg b from rfl, r_neg]
  exact W.Zneg h
theorem Res.Cg.sub {a b c d : R} (h : W.Cg a b) (h' : W.Cg c d) :
    W.Cg (S.op.sub a c) (S.op.sub b d) := Res.Cg.add W h (Res.Cg.neg W h')
theorem Res.Cg.Z {a b : R} (h : W.Cg a b) (hb : W.Z b) : W.Z a := by
  have e : a = S.add (S.op.sub a b) b := by
    show a = S.add (S.add a (S.neg b)) b
    rw [S.add_assoc, S.add_comm (S.neg b) b, S.add_neg, S.add_zero]
  rw [e]; exact W.Zadd _ _ h hb
theorem Res.Cg.Z' {a b : R} (h : W.Cg a b) (ha : W.Z a) : W.Z b := Res.Cg.Z W (Res.Cg.symm W h) ha
theorem Res.Cg.zero {a : R} (h : W.Z a) : W.Cg a S.zero := by
  unfold Res.Cg; rw [r_subzero]; exact h

def Res.ZV (u : V3 R) : Prop := W.Z u.x ∧ W.Z u.y ∧ W.Z u.z
def Res.Cg3 (u v : V3 R) : Prop := W.Cg u.x v.x ∧ W.Cg u.y v.y ∧ W.Cg u.z v.z

theorem Res.Cg3.rfl' (u : V3 R) : W.Cg3 u u := ⟨Res.Cg.rfl' W _, Res.Cg.rfl' W _, Res.Cg.rfl' W _⟩
theorem Res.Cg3.of_eq {u v : V3 R} (e : u = v) : W.Cg3 u v := by rw [e]; exact Res.Cg3.rfl' W v
theorem Res.Cg3.symm {u v : V3 R} (h : W.Cg3 u v) : W.Cg3 v u :=
  ⟨Res.Cg.symm W h.1, Res.Cg.symm W h.2.1, Res.Cg.symm W h.2.2⟩
theorem Res.Cg3.trans {u v w : V3 R} (h : W.Cg3 u v) (h' : W.Cg3 v w) : W.Cg3 u w :=
  ⟨Res.Cg.trans W h.1 h'.1, Res.Cg.trans W h.2.1 h'.2.1, Res.Cg.trans W h.2.2 h'.2.2⟩

theorem Res.Cg_dot {u u' v v' : V3 R} (hu : W.Cg3 u u') (hv : W.Cg3 v v') :
    W.Cg (dot S.op u v) (dot S.op u' v') :=
  Res.Cg.add W (Res.Cg.add W (Res.Cg.mul W hu.1 hv.1) (Res.Cg.mul W hu.2.1 hv.2.1)) (Res.Cg.mul W hu.2.2 hv.2.2)

theorem Res.Cg3_cross {u u' v v' : V3 R} (hu : W.Cg3 u u') (hv : W.Cg3 v v') :
    W.Cg3 (cross S.op u v) (cross S.op u' v') :=
  ⟨Res.Cg.sub W (Res.Cg.mul W hu.2.1 hv.2.2) (Res.Cg.mul W hu.2.2 hv.2.1),
   Res.Cg.sub W (Res.Cg.mul W hu.2.2 hv.1) (Res.Cg.mul W hu.1 hv.2.2),
   Res.Cg.sub W (Res.Cg.mul W hu.1 hv.2.1) (Res.Cg.mul W hu.2.1 hv.1)⟩

theorem Res.Cg_det {u u' v v' w w' : V3 R} (hu : W.Cg3 u u') (hv : W.Cg3 v v') (hw : W.Cg3 w w') :
    W.Cg (det3 S.op u v w) (det3 S.op u' v' w') :=
  Res.Cg_dot W hu (Res.Cg3_cross W hv hw)

theorem Res.Cg3_smul {a b : R} {u v : V3 R} (h : W.Cg a b) (hv : W.Cg3 u v) :
    W.Cg3 (smul S.op a u) (smul S.op b v) :=
  ⟨Res.Cg.mul W h hv.1, Res.Cg.mul W h hv.2.1, Res.Cg.mul W h hv.2.2⟩

theorem Res.Cg3_vadd {u u' v v' : V3 R} (hu : W.Cg3 u u') (hv : W.Cg3 v v') :
    W.Cg3 (vadd S.op u v) (vadd S.op u' v') :=
  ⟨Res.Cg.add W hu.1 hv.1, Res.Cg.add W hu.2.1 hv.2.1, Res.Cg.add W hu.2.2 hv.2.2⟩

theorem Res.Cg3_mulMV (M : M3 R) {u v : V3 R} (h : W.Cg3 u v) :
    W.Cg3 (mulMV S.op M u) (mulMV S.op M v) :=
  ⟨Res.Cg_dot W (Res.Cg3.rfl' W _) h, Res.Cg_dot W (Res.Cg3.rfl' W _) h, Res.Cg_dot W (Res.Cg3.rfl' W _) h⟩

theorem Res.Z_det1 {u : V3 R} (h : W.ZV u) (v w : V3 R) : W.Z (det3 S.op u v w) :=
  W.Zadd _ _ (W.Zadd _ _ (W.Zmul' _ h.1) (W.Zmul' _ h.2.1)) (W.Zmul' _ h.2.2)

theorem Res.ZV_smul {u : V3 R} (h : W.ZV u) (c : R) : W.ZV (smul S.op c u) :=
  ⟨W.Zmul _ _ h.1, W.Zmul _ _ h.2.1, W.Zmul _ _ h.2.2⟩

def Res.PEq (u v : V3 R) : Prop :=
  ∃ α β : R, ¬ W.Z α ∧ ¬ W.Z β ∧ W.Cg3 (smul S.op α u) (smul S.op β v)

theorem Res.PEq.symm {u v : V3 R} (h : W.PEq u v) : W.PEq v u := by
  obtain ⟨α, β, ha, hb, hc⟩ := h
  exact ⟨β, α, hb, ha, Res.Cg3.symm W hc⟩

theorem smul_smul' (a b : R) (u : V3 R) :
    smul S.op a (smul S.op b u) = smul S.op (S.op.mul a b) u := smul_smul S u a b

theorem smul_comm' (a b : R) (u : V3 R) :
    smul S.op a (smul S.op b u) = smul S.op b (smul S.op a u) := by
  rw [smul_smul', smul_smul', show S.op.mul a b = S.op.mul b a from S.mul_comm a b]

theorem Res.PEq.trans {u v w : V3 R} (h : W.PEq u v) (h' : W.PEq v w) : W.PEq u w := by
  obtain ⟨α, β, ha, hb, hc⟩ := h
  obtain ⟨γ, δ, hg, hd, hc'⟩ := h'
  refine ⟨S.mul γ α, S.mul β δ, W.U_mul hg ha, W.U_mul hb hd, ?_⟩
  have e1 : W.Cg3 (smul S.op γ (smul S.op α u)) (smul S.op γ (smul S.op β v)) :=
    Res.Cg3_smul W (Res.Cg.rfl' W γ) hc
  have e2 : W.Cg3 (smul S.op β (smul S.op γ v)) (smul S.op β (smul S.op δ w)) :=
    Res.Cg3_smul W (Res.Cg.rfl' W β) hc'
  rw [smul_comm' γ β v] at e1
  have e3 := Res.Cg3.trans W e1 e2
  rw [smul_smul', smul_smul'] at e3
  exact e3

theorem Res.PEq.rfl' (u : V3 R) : W.PEq u u := ⟨S.one, S.one, W.Z1, W.Z1, Res.Cg3.rfl' W _⟩

theorem Res.PEq.of_cg {u u' v : V3 R} (hc : W.Cg3 u' u) (h : W.PEq u v) : W.PEq u' v := by
  obtain ⟨α, β, ha, hb, hh⟩ := h
  exact ⟨α, β, ha, hb, Res.Cg3.trans W (Res.Cg3_smul W (Res.Cg.rfl' W α) hc) hh⟩

theorem Res.PEq.of_smul {c : R} (hc : ¬ W.Z c) (u : V3 R) : W.PEq (smul S.op c u) u :=
  ⟨S.one, c, W.Z1, hc, Res.Cg3.of_eq W (by rw [smul_smul']; exact congrArg (fun t => smul S.op t u) (S.one_mul c))⟩

theorem Res.PEq.of_smul_eq {a b : R} {u v : V3 R} (ha : ¬ W.Z a) (hb : ¬ W.Z b)
    (e : smul S.op a u = smul S.op b v) : W.PEq u v := ⟨a, b, ha, hb, Res.Cg3.of_eq W e⟩

theorem Res.PEq.mat {u v : V3 R} (M : M3 R) (h : W.PEq u v) : W.PEq (mulMV S.op M u) (mulMV S.op M v) := by
  obtain ⟨α, β, ha, hb, hh⟩ := h
  refine ⟨α, β, ha, hb, ?_⟩
  rw [← mulMV_smul S M u α, ← mulMV_smul S M v β]
  exact Res.Cg3_mulMV W M hh

theorem Res.PEq_detZ {u1 u2 u3 v1 v2 v3 : V3 R} (h1 : W.PEq u1 v1) (h2 : W.PEq u2 v2) (h3 : W.PEq u3 v3)
    (hv : W.Z (det3 S.op v1 v2 v3)) : W.Z (det3 S.op u1 u2 u3) := by
  obtain ⟨a1, b1, ha1, hb1, c1⟩ := h1
  obtain ⟨a2, b2, ha2, hb2, c2⟩ := h2
  obtain ⟨a3, b3, ha3, hb3, c3⟩ := h3
  have hc := Res.Cg_det W c1 c2 c3
  rw [det_smul, det_smul] at hc
  have hz : W.Z (S.op.mul (S.op.mul (S.op.mul a1 a2) a3) (det3 S.op u1 u2 u3)) :=
    Res.Cg.Z W hc (W.Zmul _ _ hv)
  exact W.Z_cancel (W.U_mul (W.U_mul ha1 ha2) ha3) hz

theorem Res.PEq_detU {u1 u2 u3 v1 v2 v3 : V3 R} (h1 : W.PEq u1 v1) (h2 : W.PEq u2 v2) (h3 : W.PEq u3 v3)
    (hv : ¬ W.Z (det3 S.op v1 v2 v3)) : ¬ W.Z (det3 S.op u1 u2 u3) := fun hu =>
  hv (Res.PEq_detZ W (Res.PEq.symm W h1) (Res.PEq.symm W h2) (Res.PEq.symm W h3) hu)

def rot {A : Type} (u : V3 A) : V3 A := ⟨u.y, u.z, u.x⟩

theorem cross_rot (u v : V3 R) : cross S.op (rot u) (rot v) = rot (cross S.op u v) := rfl

theorem Res.PEq.unrot {u v : V3 R} (h : W.PEq (rot u) (rot v)) : W.PEq u v := by
  obtain ⟨α, β, ha, hb, hh⟩ := h
  exact ⟨α, β, ha, hb, ⟨hh.2.2, hh.1, hh.2.1⟩⟩

theorem r_cg_swap (a b : R) : S.op.sub (S.mul a b) (S.mul b a) = S.zero := by
  rw [S.mul_comm]; exact S.sub_self _

theorem Res.crossPEq_x {w x : V3 R} (hx : ¬ W.Z x.x) (hw : ¬ W.ZV w)
    (hc : W.ZV (cross S.op w x)) : W.PEq w x := by

  have ey : W.Cg (S.mul x.x w.y) (S.mul w.x x.y) := by
    have h := hc.2.2

    apply Res.Cg.symm W
    apply Res.Cg.trans W h
    exact Res.Cg.of_eq W (S.mul_comm _ _)
  have ez : W.Cg (S.mul x.x w.z) (S.mul w.x x.z) := by
    have h := hc.2.1
    have h' : W.Cg (S.mul w.z x.x) (S.mul w.x x.z) := h
    exact Res.Cg.trans W (Res.Cg.of_eq W (S.mul_comm _ _)) h'
  have hwx : ¬ W.Z w.x := by
    intro h0
    apply hw
    refine ⟨h0, ?_, ?_⟩
    · exact W.Z_cancel hx (Res.Cg.Z W ey (W.Zmul' _ h0))
    · exact W.Z_cancel hx (Res.Cg.Z W ez (W.Zmul' _ h0))
  exact ⟨x.x, w.x, hx, hwx, Res.Cg.of_eq W (S.mul_comm _ _), ey, ez⟩

theorem Res.crossPEq {w x : V3 R} (hw : ¬ W.ZV w) (hx : ¬ W.ZV x)
    (hc : W.ZV (cross S.op w x)) : W.PEq w x := by
  cases W.Zem x.x with
  | inr h => exact Res.crossPEq_x W h hw hc
  | inl h0 =>
    cases W.Zem x.y with
    | inr h =>

      have hw' : ¬ W.ZV (rot w) := fun h' => hw ⟨h'.2.2, h'.1, h'.2.1⟩
      have hc' : W.ZV (cross S.op (rot w) (rot x)) := by
        rw [cross_rot]; exact ⟨hc.2.1, hc.2.2, hc.1⟩
      exact Res.PEq.unrot W (Res.crossPEq_x W (x := rot x) h hw' hc')
    | inl h1 =>
      cases W.Zem x.z with
      | inr h =>
        have hw' : ¬ W.ZV (rot (rot w)) := fun h' => hw ⟨h'.2.1, h'.2.2, h'.1⟩
        have hc' : W.ZV (cross S.op (rot (rot w)) (rot (rot x))) := by
          rw [cross_rot, cross_rot]; exact ⟨hc.2.2, hc.1, hc.2.1⟩
        exact Res.PEq.unrot W (Res.PEq.unrot W (Res.crossPEq_x W (x := rot (rot x)) h hw' hc'))
      | inl h2 => exact absurd ⟨h0, h1, h2⟩ hx

theorem r_par (s s' u w ya yb ye : R) :
    S.op.sub (S.mul s (S.add ya (S.mul (S.mul u s') yb)))
      (S.add (S.add (S.mul s ya) (S.mul u yb)) (S.mul w ye))
    = S.op.add (S.op.sub (S.mul (S.mul s s') (S.mul u yb)) (S.mul u yb)) (S.op.neg (S.mul w ye)) :=
  ringR S (envR S.zero [s, s', u, w, ya, yb, ye])
    (eop.sub (eop.mul (.v 0) (eop.add (.v 4) (eop.mul (eop.mul (.v 2) (.v 1)) (.v 5))))
      (eop.add (eop.add (eop.mul (.v 0) (.v 4)) (eop.mul (.v 2) (.v 5))) (eop.mul (.v 3) (.v 6))))
    (eop.add (eop.sub (eop.mul (eop.mul (.v 0) (.v 1)) (eop.mul (.v 2) (.v 5))) (eop.mul (.v 2) (.v 5)))
      (eop.neg (eop.mul (.v 3) (.v 6)))) (by decide +kernel)

theorem Res.par_comp {s s' u w ya yb ye : R} (hs : W.Cg (S.mul s s') S.one) (hw : W.Z w) :
    W.Cg (S.mul s (S.add ya (S.mul (S.mul u s') yb)))
      (S.add (S.add (S.mul s ya) (S.mul u yb)) (S.mul w ye)) := by
  unfold Res.Cg; rw [r_par]
  refine W.Zadd _ _ ?_ (W.Zneg (W.Zmul' _ hw))
  have h1 : W.Cg (S.mul (S.mul s s') (S.mul u yb)) (S.mul S.one (S.mul u yb)) :=
    Res.Cg.mul W hs (Res.Cg.rfl' W _)
  rw [S.one_mul] at h1
  exact h1

theorem Res.par_step {Ya Yb Ye Pa Pb Pe Pi : V3 R}
    (ha : W.PEq Ya Pa) (hb : W.PEq Yb Pb) (he : W.PEq Ye Pe)
    (c1 : W.Z (det3 S.op Pa Pb Pi)) (c2 : ¬ W.Z (det3 S.op Pa Pb Pe))
    (c3 : ¬ W.Z (det3 S.op Pi Pb Pe)) (c4 : ¬ W.Z (det3 S.op Pa Pi Pe)) :
    ∃ t, ¬ W.Z t ∧ W.PEq (vadd S.op Ya (smul S.op t Yb)) Pi := by
  have hi := Res.PEq.rfl' W Pi
  have hs : ¬ W.Z (det3 S.op Pi Yb Ye) := Res.PEq_detU W hi hb he c3
  have hu : ¬ W.Z (det3 S.op Ya Pi Ye) := Res.PEq_detU W ha hi he c4
  have hD : ¬ W.Z (det3 S.op Ya Yb Ye) := Res.PEq_detU W ha hb he c2
  have hw : W.Z (det3 S.op Ya Yb Pi) := Res.PEq_detZ W ha hb hi c1
  obtain ⟨s', hs'⟩ := W.Zinv _ hs
  have hs'u : ¬ W.Z s' := fun h => W.Z1 (Res.Cg.Z' W hs' (W.Zmul _ _ h))
  refine ⟨S.mul (det3 S.op Ya Pi Ye) s', W.U_mul hu hs'u, ?_⟩
  refine ⟨det3 S.op Pi Yb Ye, det3 S.op Ya Yb Ye, hs, hD, ?_⟩
  rw [cramer S Ya Yb Ye Pi]
  exact ⟨Res.par_comp W hs' hw, Res.par_comp W hs' hw, Res.par_comp W hs' hw⟩

theorem Res.int_step {Ya Yb Yc Yd Ye Pa Pb Pc Pd Pe X : V3 R}
    (ha : W.PEq Ya Pa) (hb : W.PEq Yb Pb) (hc : W.PEq Yc Pc) (hd : W.PEq Yd Pd) (he : W.PEq Ye Pe)
    (c1 : W.Z (det3 S.op Pa Pb X)) (c2 : W.Z (det3 S.op Pc Pd X))
    (c3 : ¬ W.Z (det3 S.op Pc Pd Pe)) (c4 : ¬ W.Z (det3 S.op X Pc Pe))
    (c5 : ¬ W.Z (det3 S.op Pa Pb Pd) ∨ ¬ W.Z (det3 S.op Pa Pb Pc)) :
    W.PEq (cross S.op (cross S.op Ya Yb) (cross S.op Yc Yd)) X := by
  have hx := Res.PEq.rfl' W X
  apply Res.crossPEq W
  · intro hW
    cases c5 with
    | inl h =>
      have hu : ¬ W.Z (S.op.mul (det3 S.op Ya Yb Yd) (det3 S.op Yc Yd Ye)) :=
        W.U_mul (Res.PEq_detU W ha hb hd h) (Res.PEq_detU W hc hd he c3)
      rw [← detW1 S Ya Yb Yc Yd Ye] at hu
      exact hu (Res.Z_det1 W hW _ _)
    | inr h =>
      have hu : ¬ W.Z (S.op.neg (S.op.mul (det3 S.op Ya Yb Yc) (det3 S.op Yc Yd Ye))) :=
        W.U_neg (W.U_mul (Res.PEq_detU W ha hb hc h) (Res.PEq_detU W hc hd he c3))
      rw [← detW2 S Ya Yb Yc Yd Ye, det_swap12 S] at hu
      exact hu (W.Zneg (Res.Z_det1 W hW _ _))
  · intro hX
    exact c4 (Res.Z_det1 W hX _ _)
  · rw [ccX]
    have z1 : W.Z (det3 S.op Ya Yb X) := Res.PEq_detZ W ha hb hx c1
    have z2 : W.Z (det3 S.op Yc Yd X) := Res.PEq_detZ W hc hd hx c2
    exact ⟨W.Zsub (W.Zmul' _ z1) (W.Zmul' _ z2), W.Zsub (W.Zmul' _ z1) (W.Zmul' _ z2),
      W.Zsub (W.Zmul' _ z1) (W.Zmul' _ z2)⟩

end
end LiftP
