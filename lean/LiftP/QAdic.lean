import LiftP.Modes
set_option genInjectivity false
set_option genCtorIdx false
namespace LiftP
open DesignKit

def nonAt (q : Nat) (C : Cfg) (ch : Chart) (e : Env Int) : Bool :=
  allTri C.n (fun i j k => colB C.lines i j k || !dvdB q (det3Z (ptI ch e i) (ptI ch e j) (ptI ch e k)))

theorem det_ptI (ch : Chart) (e : Env Int) (i j k : Nat) :
    det3Z (ptI ch e i) (ptI ch e j) (ptI ch e k) = evP intCR e (detT ch i j k) := det_ptV ch e i j k

theorem qad_of_seq {q : Nat} (hq : 0 < q) {C : Cfg} {ch : Chart} (E : Nat → Env Int)
    (ha : ∀ k, CgE (q ^ (k+1)) (E (k+1)) (E k))
    (hb : ∀ k i j l, i < j → j < l → l < C.n → colB C.lines i j l = true →
      Cg (q ^ k) (evP intCR (E k) (detT ch i j l)) 0)
    (hc : ∀ k, CgE q (E k) (E 0))
    (hd : nonAt q C ch (E 0) = true) : QAd q C := by
  refine ⟨fun k i => ptI ch (E k) i, ?_, ?_, ?_⟩
  · intro k i _
    have h := ptV_cg (ha k) ch i
    exact ⟨cg_weaken (M := q) h.1, cg_weaken (M := q) h.2.1, cg_weaken (M := q) h.2.2⟩
  · intro k i j l hT
    refine all_of_sorted (n := C.n) (fun i j l => OnLine C i j l →
        ((q ^ k : Nat) : Int) ∣ det3Z (ptI ch (E k) i) (ptI ch (E k) j) (ptI ch (E k) l))
      ?_ ?_ ?_ i j l hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1 hT.2.2.2.2.1 hT.2.2.2.2.2
    · intro i j l h ho
      rw [det3Z_sw12]; exact zdvd_neg (h ho.sw12)
    · intro i j l h ho
      rw [det3Z_sw23]; exact zdvd_neg (h ho.sw23)
    · intro i j l hij hjl hl ho
      rw [det_ptI]
      exact cg_zero_iff_r (hb k i j l hij hjl hl (colB_of_on ho))
  · intro k i j l hT
    refine all_of_sorted (n := C.n) (fun i j l => ¬ OnLine C i j l →
        ¬ (q : Int) ∣ det3Z (ptI ch (E k) i) (ptI ch (E k) j) (ptI ch (E k) l))
      ?_ ?_ ?_ i j l hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1 hT.2.2.2.2.1 hT.2.2.2.2.2
    · intro i j l h ho hd'
      rw [det3Z_sw12] at hd'; exact h (fun o => ho o.sw12) (zdvd_of_neg hd')
    · intro i j l h ho hd'
      rw [det3Z_sw23] at hd'; exact h (fun o => ho o.sw23) (zdvd_of_neg hd')
    · intro i j l hij hjl hl ho hdv
      have h1 : (colB C.lines i j l || !dvdB q (det3Z (ptI ch (E 0) i) (ptI ch (E 0) j) (ptI ch (E 0) l))) = true :=
        allTri_spec hd i j l hij hjl hl
      rw [colB_false ho] at h1
      have h2 : (!dvdB q (det3Z (ptI ch (E 0) i) (ptI ch (E 0) j) (ptI ch (E 0) l))) = true := h1
      have hz : Cg q (evP intCR (E k) (detT ch i j l)) 0 := by
        rw [← det_ptI]; exact cg_zero_iff_l hdv
      have hz0 : Cg q (evP intCR (E 0) (detT ch i j l)) 0 := Cg.trans (Cg.symm (evP_cg (hc k) _)) hz
      rw [← det_ptI] at hz0
      exact dvdB_false hq (notT h2) hz0

def setE (s : SCert) (e : Env Int) : Env Int :=
  match s.sb with
  | true => e.set s.sr (evP intCR e s.ss)
  | false => e

theorem CgE_set2 {N : Nat} {e e' : Env Int} {v v' : Int} (h : CgE N e e') (hv : Cg N v v') :
    ∀ r, CgE N (e.set r v) (e'.set r v')
  | 0 => ⟨hv, h.2.1, h.2.2⟩
  | 1 => ⟨h.1, hv, h.2.2⟩
  | _+2 => ⟨h.1, h.2.1, hv⟩

theorem setE_cg (s : SCert) {N : Nat} {e e' : Env Int} (h : CgE N e e') : CgE N (setE s e) (setE s e') := by
  cases hb : s.sb with
  | false =>
    show CgE N (match s.sb with | true => e.set s.sr (evP intCR e s.ss) | false => e)
      (match s.sb with | true => e'.set s.sr (evP intCR e' s.ss) | false => e')
    rw [hb]; exact h
  | true =>
    show CgE N (match s.sb with | true => e.set s.sr (evP intCR e s.ss) | false => e)
      (match s.sb with | true => e'.set s.sr (evP intCR e' s.ss) | false => e')
    rw [hb]; exact CgE_set2 h (evP_cg h s.ss) s.sr

theorem f_setE {s : SCert} (hs : s.subOK = true) (e : Env Int) : evP intCR (setE s e) s.f = evP intCR e s.f := by
  cases hb : s.sb with
  | false =>
    show evP intCR (match s.sb with | true => e.set s.sr (evP intCR e s.ss) | false => e) s.f = _
    rw [hb]
  | true =>
    show evP intCR (match s.sb with | true => e.set s.sr (evP intCR e s.ss) | false => e) s.f = _
    rw [hb]
    exact evP_set intCR e _ s.sr s.f (SCert.subOK_t hb hs).1

theorem g0_setE {s : SCert} (hs : s.subOK = true) (e : Env Int) : evP intCR (setE s e) s.g0 = intCR.zero := by
  cases hb : s.sb with
  | false =>
    rw [SCert.g0_f hb]; rfl
  | true =>
    rw [SCert.g0_t hb]
    show evP intCR (match s.sb with | true => e.set s.sr (evP intCR e s.ss) | false => e) _ = _
    rw [hb]
    exact g0_set_zero e (SCert.subOK_t hb hs).2

structure QCert where
  q : Nat
  e0 : Env Int
  r : Nat
  inv : Int

def qadOK (C : Cfg) (s : SCert) (c : QCert) : Bool :=
  Nat.blt 0 c.q && (dvdB c.q (evP intCR c.e0 s.f) && (dvdB c.q (evP intCR c.e0 (dP c.r s.f) * c.inv - 1) &&
    (nonAt c.q C s.ch (setE s c.e0) && (s.subOK && colDivB C s.ch s.g0 s.f s.qs))))

theorem qad_single {C : Cfg} {s : SCert} {c : QCert} (hok : qadOK C s c = true) : QAd c.q C := by
  have h1 := andT hok
  have h2 := andT h1.2
  have h3 := andT h2.2
  have h4 := andT h3.2
  have h5 := andT h4.2
  have hq : 0 < c.q := bltT h1.1
  have hf0 : Cg c.q (evP intCR c.e0 s.f) 0 := dvdB_true hq h2.1
  have hd0 : Cg c.q (evP intCR c.e0 (dP c.r s.f) * c.inv) 1 := by
    obtain ⟨z, hz⟩ := dvdB_true hq h3.1
    exact ⟨z, by rw [← hz, zsub0]⟩
  have spec := hseq_spec s.f c.r c.inv hq c.e0 hf0 hd0
  refine qad_of_seq hq (ch := s.ch) (fun k => setE s (hseq s.f c.r c.inv c.q c.e0 k))
    (fun k => setE_cg s (spec k).2.2) ?_ (fun k => setE_cg s (spec k).2.1) h4.1
  intro k i j l hij hjl hl hcol
  have hf : Cg (c.q ^ k) (evP intCR (setE s (hseq s.f c.r c.inv c.q c.e0 k)) s.f) 0 := by
    rw [f_setE h5.1]; exact cg_weaken (M := c.q) (spec k).1
  exact colDiv_sound h5.2 hf (g0_setE h5.1 _) i j l hij hjl hl hcol

def qadFreeOK (C : Cfg) (ch : Chart) (q : Nat) (e0 : Env Int) : Bool :=
  Nat.blt 0 q && (nonAt q C ch e0 && colDivB C ch [] [] [])

theorem qad_free {C : Cfg} {ch : Chart} {q : Nat} {e0 : Env Int} (hok : qadFreeOK C ch q e0 = true) : QAd q C := by
  have h1 := andT hok
  have h2 := andT h1.2
  have hq : 0 < q := bltT h1.1
  exact qad_of_seq hq (ch := ch) (fun _ => e0) (fun _ => CgE.refl _ e0)
    (fun k i j l hij hjl hl hcol => colDiv_sound h2.2 (Cg.refl _ _) rfl i j l hij hjl hl hcol)
    (fun _ => CgE.refl _ e0) h2.1

end LiftP
