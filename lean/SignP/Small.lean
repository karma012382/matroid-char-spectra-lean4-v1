import SignP.Ext
import SignP.Relax
set_option genInjectivity false
set_option genCtorIdx false
namespace SignP
open LiftP DesignKit

def cfgB (C : Cfg) (x y z : Fin C.n) : Prop := Tri C x.val y.val z.val ∧ ¬ OnLine C x.val y.val z.val

section
variable {K : Type} {F : DField K} {C : Cfg}

theorem det_same13 (S : CR K) (u v : V3 K) : det3 S.op u v u = S.zero := by
  rw [det_swap23, det_same12, S.ofInt_zero]; exact S.neg_zero
theorem det_same23 (S : CR K) (u v : V3 K) : det3 S.op u v v = S.zero := by
  rw [← det_cyc, det_same12, S.ofInt_zero]

theorem cfg_rep {P : Nat → V3 K} (h : SRK F C P) (x y z : Fin C.n) :
    cfgB C x y z ↔ det3 F.toCR.op (P x.val) (P y.val) (P z.val) ≠ F.zero := by
  constructor
  · intro hb; exact (h _ _ _ hb.1).2 hb.2
  · intro hd
    have n12 : x.val ≠ y.val := fun e => hd (by rw [e, det_same12]; exact F.toCR.ofInt_zero)
    have n13 : x.val ≠ z.val := fun e => hd (by rw [e]; exact det_same13 F.toCR _ _)
    have n23 : y.val ≠ z.val := fun e => hd (by rw [e]; exact det_same23 F.toCR _ _)
    have ht : Tri C x.val y.val z.val := ⟨x.isLt, y.isLt, z.isLt, n12, n13, n23⟩
    exact ⟨ht, fun ho => hd ((h _ _ _ ht).1 ho)⟩

theorem srk_of_rep {v : Fin C.n → V3 K} (h : ∀ x y z, cfgB C x y z ↔ det3 F.toCR.op (v x) (v y) (v z) ≠ F.zero) :
    ∃ P, SRK F C P := by
  obtain ⟨P, hP⟩ : ∃ P : Nat → V3 K, ∀ i, P i.val = v i := ⟨exF ⟨F.zero, F.zero, F.zero⟩ v, exF_eq _ v⟩
  refine ⟨P, fun i j k ht => ?_⟩
  have h1 := h ⟨i, ht.1⟩ ⟨j, ht.2.1⟩ ⟨k, ht.2.2.1⟩
  rw [← hP, ← hP, ← hP] at h1
  refine ⟨fun ho => ?_, fun ho => h1.1 ⟨ht, ho⟩⟩
  cases F.dec (det3 F.toCR.op (P i) (P j) (P k)) with
  | inl h0 => exact h0
  | inr h0 => exact absurd ho (h1.2 h0).2

end

def cfgM (C : Cfg) (h : ∃ (K : Type) (F : DField K) (P : Nat → V3 K), SRK F C P) (hne : ∃ x y z, cfgB C x y z) : Mat3 C.n :=
  Mat3.ofRep (cfgB C) (by obtain ⟨K, F, P, h⟩ := h; exact ⟨K, F, fun x => P x.val, cfg_rep h⟩) hne

theorem nonT_iff {C : Cfg} {i j k : Nat} : nonT C i j k = true ↔ Tri C i j k ∧ ¬ OnLine C i j k := by
  constructor
  · intro h
    have h1 := andT h
    have t := trOK_spec h1.1
    exact ⟨⟨t.hi, t.hj, t.hk, t.ij, t.ik, t.jk⟩, not_on_of_false (notT h1.2)⟩
  · intro h
    have b : ∀ {a c : Nat}, a < c → Nat.blt a c = true := fun h => Nat.ble_eq_true_of_le h
    have q : ∀ {a c : Nat}, a ≠ c → (!Nat.beq a c) = true := fun h => by rw [nbeqF h]; rfl
    obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩ := h
    show (_ && _) = true
    unfold trOK
    rw [b h1, b h2, b h3, q h4, q h5, q h6, colB_false h7]; rfl

section
variable {R K : Type} {S : CR R} {F : DField K}

def ptR (S : CR R) (pts : List (V3 R)) (i : Nat) : V3 R := nthD ⟨S.zero, S.zero, S.zero⟩ pts i

def realB (S : CR R) (z : R → Bool) (C : Cfg) (pts : List (V3 R)) : Bool :=
  allTri C.n (fun i j k => bif colB C.lines i j k then z (det3 S.op (ptR S pts i) (ptR S pts j) (ptR S pts k))
    else !z (det3 S.op (ptR S pts i) (ptR S pts j) (ptR S pts k)))

theorem realB_sound (G : Red S.op F) {C : Cfg} {pts : List (V3 R)} (h : realB S G.z C pts = true) :
    SRK F C (fun i => mapV G.f (ptR S pts i)) := by
  intro i j k hT
  refine all_of_sorted (n := C.n) (fun i j k =>
      (OnLine C i j k → det3 F.toCR.op (mapV G.f (ptR S pts i)) (mapV G.f (ptR S pts j)) (mapV G.f (ptR S pts k)) = F.zero) ∧
      (¬ OnLine C i j k → det3 F.toCR.op (mapV G.f (ptR S pts i)) (mapV G.f (ptR S pts j)) (mapV G.f (ptR S pts k)) ≠ F.zero))
    ?_ ?_ ?_ i j k hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1 hT.2.2.2.2.1 hT.2.2.2.2.2
  · intro i j k hh
    refine ⟨fun ho => ?_, fun ho => det_ne12 F (hh.2 (fun o => ho o.sw12))⟩
    rw [det_swap12, hh.1 ho.sw12]; exact F.toCR.neg_zero
  · intro i j k hh
    refine ⟨fun ho => ?_, fun ho => det_ne23 F (hh.2 (fun o => ho o.sw23))⟩
    rw [det_swap23, hh.1 ho.sw23]; exact F.toCR.neg_zero
  · intro i j k hij hjk hk
    have h1 := allTri_spec h i j k hij hjk hk
    rw [← G.hom.det3]
    cases hc : colB C.lines i j k with
    | true =>
      have h0 : (bif colB C.lines i j k then G.z (det3 S.op (ptR S pts i) (ptR S pts j) (ptR S pts k))
        else !G.z (det3 S.op (ptR S pts i) (ptR S pts j) (ptR S pts k))) = true := h1
      rw [hc] at h0
      exact ⟨fun _ => G.zt h0, fun ho => absurd (colB_iff_t hc) ho⟩
    | false =>
      have h0 : (bif colB C.lines i j k then G.z (det3 S.op (ptR S pts i) (ptR S pts j) (ptR S pts k))
        else !G.z (det3 S.op (ptR S pts i) (ptR S pts j) (ptR S pts k))) = true := h1
      rw [hc] at h0
      exact ⟨fun ho => absurd ho (not_on_of_false hc), fun _ => G.zf (notT h0)⟩

end

def cOK (p : Nat) (two : Bool) (c : Int) : Bool :=
  Nat.beq (absN c) 1 || (Nat.beq (absN c) p || (two && Nat.beq (absN c) 2))
def allC (f : Int → Bool) : List Int → Bool
  | [] => true
  | c :: l => f c && allC f l
theorem allC_spec {f : Int → Bool} : ∀ {l}, allC f l = true → ∀ c, c ∈ l → f c = true
  | _ :: _, h, c, hc => by
    have h1 := andT h
    cases hc with
    | head => exact h1.1
    | tail _ h' => exact allC_spec h1.2 c h'

structure WCert where
  ch : Chart
  us : List UnitF
  ts : List (Nat × Nat × Nat)
  ops : List Op1
  two : Bool
  ops2 : List Op1

noncomputable def WCert.ok (C : Cfg) (p : Nat) (s : WCert) : Bool :=
  wfB C s.ch && (unitsOK C s.ch s.us && (allColT C s.ts &&
    ((checkPath (uPols s.us) (detsT s.ch s.ts) s.ops && allC (cOK p s.two) (pathCs s.ops)) &&
     (!s.two || (checkPath (uPols s.us) (detsT s.ch s.ts ++ [cst 2]) s.ops2 && allC (cOK 1 false) (pathCs s.ops2))))))

section
variable {K : Type} (F : DField K)

theorem absN_ne {c : Int} (h : F.ofInt (absN c : Int) ≠ F.zero) : F.ofInt c ≠ F.zero := by
  cases c with
  | ofNat n => exact h
  | negSucc n =>
    show F.ofInt (-((n+1 : Nat) : Int)) ≠ F.zero
    rw [F.toCR.ofInt_neg]; exact neg_ne F h

theorem cOK_ne {p : Nat} {two : Bool} (hp : F.ofInt p ≠ F.zero) (h2 : two = true → F.ofInt 2 ≠ F.zero) {c : Int}
    (h : cOK p two c = true) : F.ofInt c ≠ F.zero := by
  apply absN_ne F
  cases orT h with
  | inl h => rw [Nat.eq_of_beq_eq_true h]; exact fun e => F.one_ne (F.ofInt_one.symm.trans e)
  | inr h => cases orT h with
    | inl h => rw [Nat.eq_of_beq_eq_true h]; exact hp
    | inr h => rw [Nat.eq_of_beq_eq_true (andT h).2]; exact h2 (andT h).1

theorem WCert.sound {C : Cfg} {p : Nat} {s : WCert} (hok : s.ok C p = true) {P : Nat → V3 K} (hP : SRK F C P) :
    F.ofInt p = F.zero := by
  have h1 := andT hok
  have h2 := andT h1.2
  have h3 := andT h2.2
  have h4 := andT h3.2
  have h5 := andT h4.1
  cases F.dec (F.ofInt p) with
  | inl h => exact h
  | inr hp =>
    obtain ⟨M, e, _, hce, _⟩ := chartOK_of F.res C s.ch h1.1 P (SRK.srw hP)
    have hZ := detsT_Z F.res hce h3.1
    have hU := uPols_unit F.res hce h2.1
    have two_ne : s.two = true → F.ofInt 2 ≠ F.zero := fun ht h20 => by
      have h6 := h4.2
      rw [ht] at h6
      have h7 := andT h6
      have hE := AllZ.append F.res e hZ (g := cst 2) (by rw [evP_cst]; exact h20)
      exact checkPath_sound F.res e hU s.ops2 _ hE
        (fun c hc => cOK_ne F (p := 1) (two := false) (fun h => F.one_ne (F.ofInt_one.symm.trans h)) (fun h => Bool.noConfusion h)
          (allC_spec h7.2 c hc)) h7.1
    exact (checkPath_sound F.res e hU s.ops _ hZ (fun c hc => cOK_ne F hp two_ne (allC_spec h5.2 c hc)) h5.1).elim

end

def simpB (C : Cfg) : Bool := allN (fun i => allN (fun j => Nat.beq i j || !allN (fun k => !nonT C i j k) C.n) C.n) C.n
theorem allN_false {g : Nat → Bool} : ∀ {n}, allN g n = false → ∃ x, x < n ∧ g x = false
  | n+1, h => by
    cases hg : g n with
    | false => exact ⟨n, Nat.lt_succ_self n, hg⟩
    | true =>
      have h' : (g n && allN g n) = false := h
      rw [hg] at h'
      obtain ⟨x, hx, e⟩ := allN_false (n := n) h'
      exact ⟨x, Nat.lt_succ_of_lt hx, e⟩
theorem simpB_sound {C : Cfg} (h : simpB C = true) (x y : Fin C.n) (hxy : x ≠ y) : ∃ z, cfgB C x y z := by
  have h1 := allN_spec (allN_spec h x.val x.isLt) y.val y.isLt
  cases orT h1 with
  | inl h2 => exact absurd (Fin.eq_of_val_eq (Nat.eq_of_beq_eq_true h2)) hxy
  | inr h2 =>
    obtain ⟨z, hz, e⟩ := allN_false (notT h2)
    refine ⟨⟨z, hz⟩, nonT_iff.1 ?_⟩
    cases hn : nonT C x.val y.val z with
    | true => rfl
    | false => rw [hn] at e; exact Bool.noConfusion e

end SignP
