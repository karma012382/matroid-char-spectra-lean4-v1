import LiftP.Poly3
set_option genInjectivity false
set_option genCtorIdx false
namespace LiftP
open DesignKit

def memN (i : Nat) : List Nat → Bool
  | [] => false
  | j :: l => Nat.beq i j || memN i l

def onL (l : List Nat) (i j k : Nat) : Bool := memN i l && (memN j l && memN k l)

def colB : List (List Nat) → Nat → Nat → Nat → Bool
  | [], _, _, _ => false
  | l :: L, i, j, k => onL l i j k || colB L i j k

structure Cfg where
  n : Nat
  lines : List (List Nat)

def trOK (C : Cfg) (i j k : Nat) : Bool :=
  Nat.blt i C.n && (Nat.blt j C.n && (Nat.blt k C.n &&
    (!Nat.beq i j && (!Nat.beq i k && !Nat.beq j k))))
def colT (C : Cfg) (i j k : Nat) : Bool := trOK C i j k && colB C.lines i j k
def nonT (C : Cfg) (i j k : Nat) : Bool := trOK C i j k && !colB C.lines i j k

theorem andT {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b
  · exact absurd h false_ne_true'
  · exact absurd h false_ne_true'
  · exact absurd h false_ne_true'
  · exact ⟨rfl, rfl⟩

theorem notT {a : Bool} (h : (!a) = true) : a = false := by
  cases a
  · rfl
  · exact absurd h false_ne_true'

theorem orT {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a
  · exact Or.inr h
  · exact Or.inl rfl

theorem bltT {i n : Nat} (h : Nat.blt i n = true) : i < n := Nat.le_of_ble_eq_true h

theorem beqF {i j : Nat} (h : (!Nat.beq i j) = true) : i ≠ j := Nat.ne_of_beq_eq_false (notT h)

structure TriOK (C : Cfg) (i j k : Nat) : Prop where
  hi : i < C.n
  hj : j < C.n
  hk : k < C.n
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k

theorem trOK_spec {C : Cfg} {i j k : Nat} (h : trOK C i j k = true) : TriOK C i j k := by
  have h1 := andT h
  have h2 := andT h1.2
  have h3 := andT h2.2
  have h4 := andT h3.2
  have h5 := andT h4.2
  exact ⟨bltT h1.1, bltT h2.1, bltT h3.1, beqF h4.1, beqF h5.1, beqF h5.2⟩

section
variable {R : Type} {S : CR R}

def SRW (W : Res S) (C : Cfg) (P : Nat → V3 R) : Prop :=
  ∀ i j k, i < C.n → j < C.n → k < C.n → i ≠ j → i ≠ k → j ≠ k →
    (colB C.lines i j k = true → W.Z (det3 S.op (P i) (P j) (P k))) ∧
    (colB C.lines i j k = false → ¬ W.Z (det3 S.op (P i) (P j) (P k)))

theorem SRW.col {W : Res S} {C : Cfg} {P : Nat → V3 R} (hP : SRW W C P) {i j k : Nat}
    (h : colT C i j k = true) : W.Z (det3 S.op (P i) (P j) (P k)) := by
  have h1 := andT h
  have t := trOK_spec h1.1
  exact (hP i j k t.hi t.hj t.hk t.ij t.ik t.jk).1 h1.2

theorem SRW.non {W : Res S} {C : Cfg} {P : Nat → V3 R} (hP : SRW W C P) {i j k : Nat}
    (h : nonT C i j k = true) : ¬ W.Z (det3 S.op (P i) (P j) (P k)) := by
  have h1 := andT h
  have t := trOK_spec h1.1
  exact (hP i j k t.hi t.hj t.hk t.ij t.ik t.jk).2 (notT h1.2)

theorem SRW.mat {W : Res S} {C : Cfg} {P : Nat → V3 R} (hP : SRW W C P) (M : M3 R)
    (hM : ¬ W.Z (detM S.op M)) : SRW W C (fun i => mulMV S.op M (P i)) := by
  intro i j k hi hj hk ij ik jk
  have h := hP i j k hi hj hk ij ik jk
  refine ⟨fun hc => ?_, fun hc hz => ?_⟩
  · show W.Z (det3 S.op (mulMV S.op M (P i)) (mulMV S.op M (P j)) (mulMV S.op M (P k)))
    rw [det_mul]; exact W.Zmul _ _ (h.1 hc)
  · have hz' : W.Z (det3 S.op (mulMV S.op M (P i)) (mulMV S.op M (P j)) (mulMV S.op M (P k))) := hz
    rw [det_mul] at hz'
    exact h.2 hc (W.Z_cancel hM hz')

end

inductive Step where

  | par (i a b e : Nat)

  | int (i a b c d e : Nat) (fl : Bool)

structure Chart where
  f0 : Nat
  f1 : Nat
  f2 : Nat
  f3 : Nat
  steps : List Step

def Step.pt : Step → Nat
  | .par i _ _ _ => i
  | .int i _ _ _ _ _ _ => i

def npar : List Step → Nat
  | [] => 0
  | .par _ _ _ _ :: l => npar l + 1
  | .int _ _ _ _ _ _ _ :: l => npar l

section
variable {A : Type}

def lookV (dft : V3 A) : List (Nat × V3 A) → Nat → V3 A
  | [], _ => dft
  | x :: l, i => match Nat.beq i x.1 with
    | true => x.2
    | false => lookV dft l i

def runG (o : Op A) (dft : V3 A) (par : Nat → A) : List Step → Nat → List (Nat × V3 A) → List (Nat × V3 A)
  | [], _, st => st
  | .par i a b _ :: rest, r, st =>
      runG o dft par rest (r+1) ((i, vadd o (lookV dft st a) (smul o (par r) (lookV dft st b))) :: st)
  | .int i a b c d _ _ :: rest, r, st =>
      runG o dft par rest r
        ((i, cross o (cross o (lookV dft st a) (lookV dft st b)) (cross o (lookV dft st c) (lookV dft st d))) :: st)

def frameG (z o : A) (ch : Chart) : List (Nat × V3 A) :=
  [(ch.f3, ⟨o, o, o⟩), (ch.f2, ⟨z, z, o⟩), (ch.f1, ⟨z, o, z⟩), (ch.f0, ⟨o, z, z⟩)]

def realG (op : Op A) (z o : A) (par : Nat → A) (ch : Chart) : List (Nat × V3 A) :=
  runG op ⟨z, z, z⟩ par ch.steps 0 (frameG z o ch)

def nthD (d : A) : List A → Nat → A
  | [], _ => d
  | x :: _, 0 => x
  | _ :: l, k+1 => nthD d l k

end

def realP (ch : Chart) : List (Nat × V3 Pol) := realG polOp (cst 0) (cst 1) var ch
def dftP : V3 Pol := ⟨cst 0, cst 0, cst 0⟩
def ptP (ch : Chart) (i : Nat) : V3 Pol := lookV dftP (realP ch) i
def detT (ch : Chart) (i j k : Nat) : Pol := det3 polOp (ptP ch i) (ptP ch j) (ptP ch k)

def wfStep (C : Cfg) (pl : List Nat) : Step → Bool
  | .par i a b e => memN a pl && (memN b pl && (memN e pl && (colT C a b i &&
      (nonT C a b e && (nonT C i b e && nonT C a i e)))))
  | .int i a b c d e fl => memN a pl && (memN b pl && (memN c pl && (memN d pl && (memN e pl &&
      (colT C a b i && (colT C c d i && (nonT C c d e && (nonT C i c e &&
      (match fl with
       | true => nonT C a b d
       | false => nonT C a b c)))))))))

def allPl (pl : List Nat) : Nat → Bool
  | 0 => true
  | k+1 => memN k pl && allPl pl k

def wfSteps (C : Cfg) : List Nat → List Step → Bool
  | pl, [] => allPl pl C.n
  | pl, s :: rest => wfStep C pl s && wfSteps C (s.pt :: pl) rest

def wfFrame (C : Cfg) (ch : Chart) : Bool :=
  nonT C ch.f0 ch.f1 ch.f2 && (nonT C ch.f3 ch.f1 ch.f2 && (nonT C ch.f0 ch.f3 ch.f2 && nonT C ch.f0 ch.f1 ch.f3))

def wfB (C : Cfg) (ch : Chart) : Bool :=
  wfFrame C ch && (wfSteps C [ch.f3, ch.f2, ch.f1, ch.f0] ch.steps && Nat.ble (npar ch.steps) 3)

theorem memN_cons {i j : Nat} {l : List Nat} (h : memN i (j :: l) = true) : i = j ∨ memN i l = true := by
  cases orT h with
  | inl h' => exact Or.inl (Nat.eq_of_beq_eq_true h')
  | inr h' => exact Or.inr h'

theorem allPl_spec {pl : List Nat} : ∀ {n}, allPl pl n = true → ∀ i, i < n → memN i pl = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n+1, h, i, hi => by
    have h1 := andT h
    cases Nat.lt_or_ge i n with
    | inl hl => exact allPl_spec h1.2 i hl
    | inr hg =>
      have e : i = n := Nat.le_antisymm (Nat.le_of_lt_succ hi) hg
      rw [e]; exact h1.1

section
variable {R : Type} {S : CR R} (W : Res S)

def Inv (P : Nat → V3 R) (dft : V3 R) (st : List (Nat × V3 R)) (pl : List Nat) : Prop :=
  ∀ j, memN j pl = true → W.PEq (lookV dft st j) (P j)

theorem Inv.nil (P : Nat → V3 R) (dft : V3 R) : Inv W P dft [] [] := fun _ h => absurd h false_ne_true'

theorem Inv.push {P : Nat → V3 R} {dft : V3 R} {st : List (Nat × V3 R)} {pl : List Nat}
    (h : Inv W P dft st pl) {i : Nat} {v : V3 R} (hv : W.PEq v (P i)) :
    Inv W P dft ((i, v) :: st) (i :: pl) := by
  intro j hj
  show W.PEq (match Nat.beq j i with | true => v | false => lookV dft st j) (P j)
  cases hb : Nat.beq j i with
  | true =>
    have e : j = i := Nat.eq_of_beq_eq_true hb
    subst e; exact hv
  | false =>
    have hm : memN j pl = true := by
      have h2 : (Nat.beq j i || memN j pl) = true := hj
      rw [hb] at h2; exact h2
    exact h j hm

theorem add_succ' (r : Nat) : ∀ j, r + 1 + j = r + (j + 1)
  | 0 => rfl
  | j+1 => congrArg Nat.succ (add_succ' r j)

theorem zero_add' : ∀ j : Nat, 0 + j = j
  | 0 => rfl
  | j+1 => congrArg Nat.succ (zero_add' j)

theorem chart_ind (C : Cfg) (P : Nat → V3 R) (hP : SRW W C P) (dft : V3 R) :
    ∀ (steps : List Step) (st : List (Nat × V3 R)) (pl : List Nat) (r : Nat),
      Inv W P dft st pl → wfSteps C pl steps = true →
      ∃ post : List R, post.length = npar steps ∧ (∀ j, j < npar steps → ¬ W.Z (nthD S.zero post j)) ∧
        ∀ par : Nat → R, (∀ j, j < npar steps → par (r + j) = nthD S.zero post j) →
          ∃ plF, Inv W P dft (runG S.op dft par steps r st) plF ∧ ∀ i, i < C.n → memN i plF = true
  | [], st, pl, _, hI, hw => ⟨[], rfl, fun j hj => absurd hj (Nat.not_lt_zero j),
      fun _ _ => ⟨pl, hI, allPl_spec hw⟩⟩
  | .par i a b e :: rest, st, pl, r, hI, hw => by
    have h0 := andT hw
    have w1 := andT h0.1
    have w2 := andT w1.2
    have w3 := andT w2.2
    have w4 := andT w3.2
    have w5 := andT w4.2
    have w6 := andT w5.2
    obtain ⟨t, ht, hpe⟩ := Res.par_step W (hI a w1.1) (hI b w2.1) (hI e w3.1)
      (hP.col w4.1) (hP.non w5.1) (hP.non w6.1) (hP.non w6.2)
    have hI' := Inv.push W hI hpe
    obtain ⟨post, hlen, hnz, hpar⟩ := chart_ind C P hP dft rest _ (i :: pl) (r+1) hI' h0.2
    refine ⟨t :: post, congrArg Nat.succ hlen, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero => exact ht
      | succ j => exact hnz j (Nat.lt_of_succ_lt_succ hj)
    · intro par hc
      have hr : par r = t := hc 0 (Nat.succ_pos _)
      show ∃ plF, Inv W P dft (runG S.op dft par rest (r+1)
        ((i, vadd S.op (lookV dft st a) (smul S.op (par r) (lookV dft st b))) :: st)) plF ∧ _
      rw [hr]
      exact hpar par (fun j hj => by
        rw [add_succ']; exact hc (j+1) (Nat.succ_lt_succ hj))
  | .int i a b c d e fl :: rest, st, pl, r, hI, hw => by
    have h0 := andT hw
    have w1 := andT h0.1
    have w2 := andT w1.2
    have w3 := andT w2.2
    have w4 := andT w3.2
    have w5 := andT w4.2
    have w6 := andT w5.2
    have w7 := andT w6.2
    have w8 := andT w7.2
    have w9 := andT w8.2
    have c5 : ¬ W.Z (det3 S.op (P a) (P b) (P d)) ∨ ¬ W.Z (det3 S.op (P a) (P b) (P c)) := by
      revert w9
      cases fl with
      | true => intro w9; exact Or.inl (hP.non w9.2)
      | false => intro w9; exact Or.inr (hP.non w9.2)
    have hpe := Res.int_step W (hI a w1.1) (hI b w2.1) (hI c w3.1) (hI d w4.1) (hI e w5.1)
      (hP.col w6.1) (hP.col w7.1) (hP.non w8.1) (hP.non w9.1) c5
    have hI' := Inv.push W hI hpe
    obtain ⟨post, hlen, hnz, hpar⟩ := chart_ind C P hP dft rest _ (i :: pl) r hI' h0.2
    exact ⟨post, hlen, hnz, fun par hc => hpar par hc⟩

def e100 (S : CR R) : V3 R := ⟨S.ofInt 1, S.ofInt 0, S.ofInt 0⟩
def e010 (S : CR R) : V3 R := ⟨S.ofInt 0, S.ofInt 1, S.ofInt 0⟩
def e001 (S : CR R) : V3 R := ⟨S.ofInt 0, S.ofInt 0, S.ofInt 1⟩
def e111 (S : CR R) : V3 R := ⟨S.ofInt 1, S.ofInt 1, S.ofInt 1⟩

def eE1 : V3 E := ⟨.c 1, .c 0, .c 0⟩
def eE2 : V3 E := ⟨.c 0, .c 1, .c 0⟩
def eE3 : V3 E := ⟨.c 0, .c 0, .c 1⟩
def eE4 : V3 E := ⟨.c 1, .c 1, .c 1⟩

theorem colM_e1 (c1 c2 c3 : V3 R) : mulMV S.op (colM c1 c2 c3) (e100 S) = c1 :=
  V3.ext'
    (ringR S (envR S.zero (flat2 [c1, c2, c3] [])) (mulMV eop (colM (vE 0) (vE 1) (vE 2)) eE1).x (vE 0).x (by decide +kernel))
    (ringR S (envR S.zero (flat2 [c1, c2, c3] [])) (mulMV eop (colM (vE 0) (vE 1) (vE 2)) eE1).y (vE 0).y (by decide +kernel))
    (ringR S (envR S.zero (flat2 [c1, c2, c3] [])) (mulMV eop (colM (vE 0) (vE 1) (vE 2)) eE1).z (vE 0).z (by decide +kernel))
theorem colM_e2 (c1 c2 c3 : V3 R) : mulMV S.op (colM c1 c2 c3) (e010 S) = c2 :=
  V3.ext'
    (ringR S (envR S.zero (flat2 [c1, c2, c3] [])) (mulMV eop (colM (vE 0) (vE 1) (vE 2)) eE2).x (vE 1).x (by decide +kernel))
    (ringR S (envR S.zero (flat2 [c1, c2, c3] [])) (mulMV eop (colM (vE 0) (vE 1) (vE 2)) eE2).y (vE 1).y (by decide +kernel))
    (ringR S (envR S.zero (flat2 [c1, c2, c3] [])) (mulMV eop (colM (vE 0) (vE 1) (vE 2)) eE2).z (vE 1).z (by decide +kernel))
theorem colM_e3 (c1 c2 c3 : V3 R) : mulMV S.op (colM c1 c2 c3) (e001 S) = c3 :=
  V3.ext'
    (ringR S (envR S.zero (flat2 [c1, c2, c3] [])) (mulMV eop (colM (vE 0) (vE 1) (vE 2)) eE3).x (vE 2).x (by decide +kernel))
    (ringR S (envR S.zero (flat2 [c1, c2, c3] [])) (mulMV eop (colM (vE 0) (vE 1) (vE 2)) eE3).y (vE 2).y (by decide +kernel))
    (ringR S (envR S.zero (flat2 [c1, c2, c3] [])) (mulMV eop (colM (vE 0) (vE 1) (vE 2)) eE3).z (vE 2).z (by decide +kernel))
theorem colM_e4 (c1 c2 c3 : V3 R) :
    mulMV S.op (colM c1 c2 c3) (e111 S) = vadd S.op (vadd S.op c1 c2) c3 :=
  V3.ext'
    (ringR S (envR S.zero (flat2 [c1, c2, c3] [])) (mulMV eop (colM (vE 0) (vE 1) (vE 2)) eE4).x (vadd eop (vadd eop (vE 0) (vE 1)) (vE 2)).x (by decide +kernel))
    (ringR S (envR S.zero (flat2 [c1, c2, c3] [])) (mulMV eop (colM (vE 0) (vE 1) (vE 2)) eE4).y (vadd eop (vadd eop (vE 0) (vE 1)) (vE 2)).y (by decide +kernel))
    (ringR S (envR S.zero (flat2 [c1, c2, c3] [])) (mulMV eop (colM (vE 0) (vE 1) (vE 2)) eE4).z (vadd eop (vadd eop (vE 0) (vE 1)) (vE 2)).z (by decide +kernel))

theorem frame_one {G : M3 R} {c : R} {u v : V3 R} (hc : ¬ W.Z c) (hG : ¬ W.Z (detM S.op G))
    (h : mulMV S.op G v = smul S.op c u) : W.PEq v (mulMV S.op (adjM S.op G) u) := by
  have e1 := adj_mul S G v
  rw [h, mulMV_smul] at e1
  exact Res.PEq.symm W (Res.PEq.of_smul_eq W hc hG e1)

theorem frame_norm (P0 P1 P2 P3 : V3 R) (h012 : ¬ W.Z (det3 S.op P0 P1 P2))
    (h312 : ¬ W.Z (det3 S.op P3 P1 P2)) (h032 : ¬ W.Z (det3 S.op P0 P3 P2))
    (h013 : ¬ W.Z (det3 S.op P0 P1 P3)) :
    ∃ M : M3 R, ¬ W.Z (detM S.op M) ∧ W.PEq (e100 S) (mulMV S.op M P0) ∧
      W.PEq (e010 S) (mulMV S.op M P1) ∧ W.PEq (e001 S) (mulMV S.op M P2) ∧
      W.PEq (e111 S) (mulMV S.op M P3) := by
  let G := colM (smul S.op (det3 S.op P3 P1 P2) P0) (smul S.op (det3 S.op P0 P3 P2) P1)
    (smul S.op (det3 S.op P0 P1 P3) P2)
  have hG : ¬ W.Z (detM S.op G) := by
    show ¬ W.Z (detM S.op (colM _ _ _))
    rw [det_colM, det_smul]
    exact W.U_mul (W.U_mul (W.U_mul h312 h032) h013) h012
  refine ⟨adjM S.op G, ?_, frame_one W h312 hG (colM_e1 _ _ _),
    frame_one W h032 hG (colM_e2 _ _ _), frame_one W h013 hG (colM_e3 _ _ _),
    frame_one W h012 hG ?_⟩
  · rw [det_adj]; exact W.U_mul hG hG
  · show mulMV S.op (colM _ _ _) (e111 S) = _
    rw [colM_e4]; exact (cramer S P0 P1 P2 P3).symm

theorem chart_main (C : Cfg) (ch : Chart) (hwf : wfB C ch = true) (P : Nat → V3 R) (hP : SRW W C P) :
    ∃ (M : M3 R) (e : Env R), ¬ W.Z (detM S.op M) ∧ (∀ j, j < npar ch.steps → ¬ W.Z (e.get j)) ∧
      ∀ i, i < C.n → W.PEq (lookV ⟨S.ofInt 0, S.ofInt 0, S.ofInt 0⟩
        (realG S.op (S.ofInt 0) (S.ofInt 1) e.get ch) i) (mulMV S.op M (P i)) := by
  have h0 := andT hwf
  have hf1 := andT h0.1
  have hf2 := andT hf1.2
  have hf3 := andT hf2.2
  have hs := andT h0.2
  have h3 : npar ch.steps ≤ 3 := Nat.le_of_ble_eq_true hs.2
  obtain ⟨M, hM, p0, p1, p2, p3⟩ := frame_norm W (P ch.f0) (P ch.f1) (P ch.f2) (P ch.f3)
    (hP.non hf1.1) (hP.non hf2.1) (hP.non hf3.1) (hP.non hf3.2)
  let P' := fun i => mulMV S.op M (P i)
  have hP' : SRW W C P' := hP.mat M hM
  have hI : Inv W P' ⟨S.ofInt 0, S.ofInt 0, S.ofInt 0⟩ (frameG (S.ofInt 0) (S.ofInt 1) ch)
      [ch.f3, ch.f2, ch.f1, ch.f0] :=
    Inv.push W (Inv.push W (Inv.push W (Inv.push W (Inv.nil W P' _) p0) p1) p2) p3
  obtain ⟨post, _, hnz, hpar⟩ := chart_ind W C P' hP' _ ch.steps _ _ 0 hI hs.1
  let e : Env R := ⟨nthD S.zero post 0, nthD S.zero post 1, nthD S.zero post 2⟩
  have he : ∀ j, j < npar ch.steps → e.get j = nthD S.zero post j := by
    intro j hj
    match j, hj with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | k+3, hk => exact absurd (Nat.lt_of_lt_of_le hk h3) (Nat.not_lt_of_le (Nat.le_add_left 3 k))
  obtain ⟨plF, hInv, hall⟩ := hpar e.get (fun j hj => by rw [zero_add']; exact he j hj)
  refine ⟨M, e, hM, fun j hj => by rw [he j hj]; exact hnz j hj, fun i hi => hInv i (hall i hi)⟩

end

section
variable {A B : Type}

structure IsHom (oA : Op A) (oB : Op B) (φ : A → B) : Prop where
  add : ∀ a b, φ (oA.add a b) = oB.add (φ a) (φ b)
  mul : ∀ a b, φ (oA.mul a b) = oB.mul (φ a) (φ b)
  neg : ∀ a, φ (oA.neg a) = oB.neg (φ a)

def mapV (φ : A → B) (v : V3 A) : V3 B := ⟨φ v.x, φ v.y, φ v.z⟩

def mapSt (φ : A → B) : List (Nat × V3 A) → List (Nat × V3 B)
  | [] => []
  | x :: l => (x.1, mapV φ x.2) :: mapSt φ l

variable {oA : Op A} {oB : Op B} {φ : A → B} (h : IsHom oA oB φ)
include h

theorem IsHom.sub (a b : A) : φ (oA.sub a b) = oB.sub (φ a) (φ b) := by
  show φ (oA.add a (oA.neg b)) = oB.add (φ a) (oB.neg (φ b))
  rw [h.add, h.neg]

theorem IsHom.vadd (u v : V3 A) : mapV φ (vadd oA u v) = vadd oB (mapV φ u) (mapV φ v) := by
  show (⟨φ (oA.add u.x v.x), φ (oA.add u.y v.y), φ (oA.add u.z v.z)⟩ : V3 B) = _
  rw [h.add, h.add, h.add]; rfl

theorem IsHom.smul (c : A) (u : V3 A) : mapV φ (smul oA c u) = smul oB (φ c) (mapV φ u) := by
  show (⟨φ (oA.mul c u.x), φ (oA.mul c u.y), φ (oA.mul c u.z)⟩ : V3 B) = _
  rw [h.mul, h.mul, h.mul]; rfl

theorem IsHom.cross (u v : V3 A) : mapV φ (cross oA u v) = cross oB (mapV φ u) (mapV φ v) := by
  show (⟨φ (oA.sub (oA.mul u.y v.z) (oA.mul u.z v.y)), φ (oA.sub (oA.mul u.z v.x) (oA.mul u.x v.z)),
    φ (oA.sub (oA.mul u.x v.y) (oA.mul u.y v.x))⟩ : V3 B) = _
  rw [h.sub, h.sub, h.sub, h.mul, h.mul, h.mul, h.mul, h.mul, h.mul]; rfl

theorem IsHom.det3 (u v w : V3 A) : φ (det3 oA u v w) = det3 oB (mapV φ u) (mapV φ v) (mapV φ w) := by
  show φ (dot oA u (LiftP.cross oA v w)) = dot oB (mapV φ u) (LiftP.cross oB (mapV φ v) (mapV φ w))
  rw [← h.cross]
  show φ (oA.add (oA.add (oA.mul u.x _) (oA.mul u.y _)) (oA.mul u.z _)) = _
  rw [h.add, h.add, h.mul, h.mul, h.mul]; rfl

theorem IsHom.look (dft : V3 A) : ∀ (st : List (Nat × V3 A)) (i : Nat),
    mapV φ (lookV dft st i) = lookV (mapV φ dft) (mapSt φ st) i
  | [], _ => rfl
  | x :: l, i => by
    show mapV φ (match Nat.beq i x.1 with | true => x.2 | false => lookV dft l i)
      = (match Nat.beq i x.1 with | true => mapV φ x.2 | false => lookV (mapV φ dft) (mapSt φ l) i)
    cases Nat.beq i x.1 with
    | true => rfl
    | false => exact IsHom.look dft l i

theorem IsHom.run (dft : V3 A) (par : Nat → A) (par' : Nat → B) (hp : ∀ j, φ (par j) = par' j) :
    ∀ (steps : List Step) (r : Nat) (st : List (Nat × V3 A)),
    mapSt φ (runG oA dft par steps r st) = runG oB (mapV φ dft) par' steps r (mapSt φ st)
  | [], _, _ => rfl
  | .par i a b _ :: rest, r, st => by
    show mapSt φ (runG oA dft par rest (r+1) _) = runG oB _ _ rest (r+1) _
    rw [IsHom.run dft par par' hp rest (r+1)]
    show runG oB _ _ rest (r+1) ((i, mapV φ (LiftP.vadd oA _ _)) :: mapSt φ st) = _
    rw [h.vadd, h.smul, h.look, h.look, hp r]
  | .int i a b c d _ _ :: rest, r, st => by
    show mapSt φ (runG oA dft par rest r _) = runG oB _ _ rest r _
    rw [IsHom.run dft par par' hp rest r]
    show runG oB _ _ rest r ((i, mapV φ (LiftP.cross oA _ _)) :: mapSt φ st) = _
    rw [h.cross, h.cross, h.cross, h.look, h.look, h.look, h.look]

end

section
variable {R : Type} (S : CR R)

theorem evP_hom (e : Env R) : IsHom polOp S.op (evP S e) :=
  ⟨evP_add S e, evP_mul S e, evP_neg S e⟩

theorem evP_pt (e : Env R) (ch : Chart) (i : Nat) :
    mapV (evP S e) (ptP ch i)
      = lookV ⟨S.ofInt 0, S.ofInt 0, S.ofInt 0⟩ (realG S.op (S.ofInt 0) (S.ofInt 1) e.get ch) i := by
  have h := evP_hom S e
  show mapV (evP S e) (lookV dftP (runG polOp dftP var ch.steps 0 (frameG (cst 0) (cst 1) ch)) i) = _
  rw [h.look, h.run dftP var e.get (evP_var S e)]
  have e0 : evP S e (cst 0) = S.ofInt 0 := evP_cst S e 0
  have e1 : evP S e (cst 1) = S.ofInt 1 := evP_cst S e 1
  show lookV ⟨evP S e (cst 0), evP S e (cst 0), evP S e (cst 0)⟩
    (runG S.op ⟨evP S e (cst 0), evP S e (cst 0), evP S e (cst 0)⟩ e.get ch.steps 0
      [(ch.f3, ⟨evP S e (cst 1), evP S e (cst 1), evP S e (cst 1)⟩),
       (ch.f2, ⟨evP S e (cst 0), evP S e (cst 0), evP S e (cst 1)⟩),
       (ch.f1, ⟨evP S e (cst 0), evP S e (cst 1), evP S e (cst 0)⟩),
       (ch.f0, ⟨evP S e (cst 1), evP S e (cst 0), evP S e (cst 0)⟩)]) i = _
  rw [e0, e1]; rfl

theorem evP_detT (e : Env R) (ch : Chart) (i j k : Nat) :
    evP S e (detT ch i j k) = det3 S.op
      (lookV ⟨S.ofInt 0, S.ofInt 0, S.ofInt 0⟩ (realG S.op (S.ofInt 0) (S.ofInt 1) e.get ch) i)
      (lookV ⟨S.ofInt 0, S.ofInt 0, S.ofInt 0⟩ (realG S.op (S.ofInt 0) (S.ofInt 1) e.get ch) j)
      (lookV ⟨S.ofInt 0, S.ofInt 0, S.ofInt 0⟩ (realG S.op (S.ofInt 0) (S.ofInt 1) e.get ch) k) := by
  show evP S e (det3 polOp (ptP ch i) (ptP ch j) (ptP ch k)) = _
  rw [(evP_hom S e).det3, evP_pt, evP_pt, evP_pt]

end

end LiftP
