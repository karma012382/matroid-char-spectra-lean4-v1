import LiftP.IntRes
set_option genInjectivity false
set_option genCtorIdx false
namespace LiftP
open DesignKit

def allK (f : Nat → Nat → Nat → Bool) (i j : Nat) : Nat → Bool
  | 0 => true
  | k+1 => (Nat.ble k j || f i j k) && allK f i j k
def allJ (f : Nat → Nat → Nat → Bool) (n i : Nat) : Nat → Bool
  | 0 => true
  | j+1 => (Nat.ble j i || allK f i j n) && allJ f n i j
def allI (f : Nat → Nat → Nat → Bool) (n : Nat) : Nat → Bool
  | 0 => true
  | i+1 => allJ f n i n && allI f n i
def allTri (n : Nat) (f : Nat → Nat → Nat → Bool) : Bool := allI f n n

theorem lt_cases_succ {i n : Nat} (hi : i < n + 1) : i < n ∨ i = n := by
  cases Nat.lt_or_ge i n with
  | inl h => exact Or.inl h
  | inr h => exact Or.inr (Nat.le_antisymm (Nat.le_of_lt_succ hi) h)

theorem bleF {a b : Nat} (h : b < a) : Nat.ble a b = false := by
  cases hb : Nat.ble a b with
  | false => rfl
  | true => exact absurd (Nat.le_of_ble_eq_true hb) (Nat.not_le_of_lt h)

theorem allK_spec {f : Nat → Nat → Nat → Bool} {i j : Nat} :
    ∀ {m}, allK f i j m = true → ∀ k, j < k → k < m → f i j k = true
  | 0, _, k, _, hk => absurd hk (Nat.not_lt_zero k)
  | m+1, h, k, hjk, hk => by
    have h1 := andT h
    cases lt_cases_succ hk with
    | inl hl => exact allK_spec h1.2 k hjk hl
    | inr he =>
      subst he
      have h2 := h1.1
      rw [bleF hjk] at h2
      exact h2

theorem allJ_spec {f : Nat → Nat → Nat → Bool} {n i : Nat} :
    ∀ {m}, allJ f n i m = true → ∀ j k, i < j → j < m → j < k → k < n → f i j k = true
  | 0, _, j, _, _, hj, _, _ => absurd hj (Nat.not_lt_zero j)
  | m+1, h, j, k, hij, hj, hjk, hk => by
    have h1 := andT h
    cases lt_cases_succ hj with
    | inl hl => exact allJ_spec h1.2 j k hij hl hjk hk
    | inr he =>
      subst he
      have h2 := h1.1
      rw [bleF hij] at h2
      exact allK_spec h2 k hjk hk

theorem allI_spec {f : Nat → Nat → Nat → Bool} {n : Nat} :
    ∀ {m}, allI f n m = true → ∀ i j k, i < m → i < j → j < k → k < n → f i j k = true
  | 0, _, i, _, _, hi, _, _, _ => absurd hi (Nat.not_lt_zero i)
  | m+1, h, i, j, k, hi, hij, hjk, hk => by
    have h1 := andT h
    cases lt_cases_succ hi with
    | inl hl => exact allI_spec h1.2 i j k hl hij hjk hk
    | inr he =>
      subst he
      exact allJ_spec h1.1 j k hij (Nat.lt_trans hjk hk) hjk hk

theorem allTri_spec {n : Nat} {f : Nat → Nat → Nat → Bool} (h : allTri n f = true) :
    ∀ i j k, i < j → j < k → k < n → f i j k = true := fun i j k hij hjk hk =>
  allI_spec h i j k (Nat.lt_trans hij (Nat.lt_trans hjk hk)) hij hjk hk

theorem all_of_sorted {n : Nat} (Pr : Nat → Nat → Nat → Prop)
    (h12 : ∀ i j k, Pr i j k → Pr j i k) (h23 : ∀ i j k, Pr i j k → Pr i k j)
    (hs : ∀ i j k, i < j → j < k → k < n → Pr i j k) :
    ∀ i j k, i < n → j < n → k < n → i ≠ j → i ≠ k → j ≠ k → Pr i j k := by
  intro i j k hi hj hk ij ik jk
  have tri : ∀ a b : Nat, a ≠ b → a < b ∨ b < a := fun a b h =>
    match Nat.lt_or_ge a b with
    | Or.inl l => Or.inl l
    | Or.inr g => Or.inr (Nat.lt_of_le_of_ne g (fun e => h e.symm))
  cases tri i j ij with
  | inl hij =>
    cases tri j k jk with
    | inl hjk => exact hs i j k hij hjk hk
    | inr hkj =>
      cases tri i k ik with
      | inl hik => exact h23 i k j (hs i k j hik hkj hj)
      | inr hki => exact h23 _ _ _ (h12 _ _ _ (hs k i j hki hij hj))
  | inr hji =>
    cases tri i k ik with
    | inl hik => exact h12 j i k (hs j i k hji hik hk)
    | inr hki =>
      cases tri j k jk with
      | inl hjk => exact h12 _ _ _ (h23 _ _ _ (hs j k i hjk hki hi))
      | inr hkj => exact h12 _ _ _ (h23 _ _ _ (h12 _ _ _ (hs k j i hkj hji hi)))

section
variable {R : Type} {S : CR R} (W : Res S)

def ptV (S : CR R) (ch : Chart) (e : Env R) (i : Nat) : V3 R :=
  lookV ⟨S.ofInt 0, S.ofInt 0, S.ofInt 0⟩ (realG S.op (S.ofInt 0) (S.ofInt 1) e.get ch) i

structure ChartOK (C : Cfg) (ch : Chart) (e : Env R) : Prop where
  par : ∀ j, j < npar ch.steps → ¬ W.Z (e.get j)
  col : ∀ i j k, colT C i j k = true → W.Z (evP S e (detT ch i j k))
  non : ∀ i j k, nonT C i j k = true → ¬ W.Z (evP S e (detT ch i j k))

theorem chartOK_of (C : Cfg) (ch : Chart) (hwf : wfB C ch = true) (P : Nat → V3 R) (hP : SRW W C P) :
    ∃ (M : M3 R) (e : Env R), ¬ W.Z (detM S.op M) ∧ ChartOK W C ch e ∧
      ∀ i, i < C.n → W.PEq (ptV S ch e i) (mulMV S.op M (P i)) := by
  obtain ⟨M, e, hM, hpar, hpe⟩ := chart_main W C ch hwf P hP
  have hP' := hP.mat M hM
  refine ⟨M, e, hM, ⟨hpar, fun i j k h => ?_, fun i j k h => ?_⟩, hpe⟩
  · have t := trOK_spec (andT h).1
    rw [evP_detT]
    exact Res.PEq_detZ W (hpe i t.hi) (hpe j t.hj) (hpe k t.hk) (hP'.col h)
  · have t := trOK_spec (andT h).1
    rw [evP_detT]
    exact Res.PEq_detU W (hpe i t.hi) (hpe j t.hj) (hpe k t.hk) (hP'.non h)

end

inductive Base where
  | par (j : Nat)
  | tri (i j k : Nat)

def Base.pol (ch : Chart) : Base → Pol
  | .par j => var j
  | .tri i j k => detT ch i j k

def Base.ok (C : Cfg) (ch : Chart) : Base → Bool
  | .par j => Nat.blt j (npar ch.steps)
  | .tri i j k => nonT C i j k

structure UnitF where
  u : Pol
  b : Base
  cof : Pol

def UnitF.ok (C : Cfg) (ch : Chart) (x : UnitF) : Bool :=
  x.b.ok C ch && eqB (mulP x.u x.cof) (x.b.pol ch)

def unitsOK (C : Cfg) (ch : Chart) : List UnitF → Bool
  | [] => true
  | x :: l => x.ok C ch && unitsOK C ch l

section
variable {R : Type} {S : CR R} (W : Res S)

theorem base_unit {C : Cfg} {ch : Chart} {e : Env R} (hc : ChartOK W C ch e) {b : Base}
    (h : b.ok C ch = true) : ¬ W.Z (evP S e (b.pol ch)) := by
  cases b with
  | par j =>
    show ¬ W.Z (evP S e (var j))
    rw [evP_var]; exact hc.par j (bltT h)
  | tri i j k => exact hc.non i j k h

theorem unitF_unit {C : Cfg} {ch : Chart} {e : Env R} (hc : ChartOK W C ch e) {x : UnitF}
    (h : x.ok C ch = true) : ¬ W.Z (evP S e x.u) := by
  have h1 := andT h
  have hb := base_unit W hc h1.1
  rw [← evP_eqB S e h1.2, evP_mul] at hb
  exact W.U_of_mul_l hb

theorem units_unit {C : Cfg} {ch : Chart} {e : Env R} (hc : ChartOK W C ch e) :
    ∀ {l : List UnitF}, unitsOK C ch l = true → ∀ x, x ∈ l → ¬ W.Z (evP S e x.u)
  | [], _, _, hx => nomatch hx
  | y :: l, h, x, hx => by
    have h1 := andT h
    cases hx with
    | head => exact unitF_unit W hc h1.1
    | tail _ hx' => exact units_unit hc h1.2 x hx'

end

inductive Op1 where
  | lin (ts : List (Nat × Pol))
  | dvs (i : Nat) (c : Int) (us : List Nat) (g : Pol)

def sumLin (E : List Pol) : List (Nat × Pol) → Pol
  | [] => []
  | t :: l => addP (mulP t.2 (nthD [] E t.1)) (sumLin E l)

def prodU (us : List Pol) : List Nat → Pol
  | [] => cst 1
  | i :: l => mulP (nthD [] us i) (prodU us l)

def idxOK (n : Nat) : List Nat → Bool
  | [] => true
  | i :: l => Nat.blt i n && idxOK n l

def lastP : List Pol → Pol
  | [] => []
  | [x] => x
  | _ :: y :: l => lastP (y :: l)

def checkPath (us : List Pol) : List Pol → List Op1 → Bool
  | E, [] => eqB (lastP E) (cst 1)
  | E, .lin ts :: rest => checkPath us (E ++ [sumLin E ts]) rest
  | E, .dvs i c us' g :: rest =>
      eqB (nthD [] E i) (mulP (cst c) (mulP (prodU us us') g)) && (idxOK us.length us' && checkPath us (E ++ [g]) rest)

def pathCs : List Op1 → List Int
  | [] => []
  | .lin _ :: rest => pathCs rest
  | .dvs _ c _ _ :: rest => c :: pathCs rest

def csNZ : List Int → Bool
  | [] => true
  | c :: l => !isZ c && csNZ l

section
variable {R : Type} {S : CR R} (W : Res S) (e : Env R)

def AllZ (E : List Pol) : Prop := ∀ x, x ∈ E → W.Z (evP S e x)

theorem nthD_mem {A : Type} (d : A) : ∀ (l : List A) (i : Nat), i < l.length → nthD d l i ∈ l
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | x :: _, 0, _ => List.Mem.head _
  | _ :: l, i+1, h => List.Mem.tail _ (nthD_mem d l i (Nat.lt_of_succ_lt_succ h))

theorem nthD_Z {E : List Pol} (hE : AllZ W e E) : ∀ i, W.Z (evP S e (nthD [] E i)) := by
  intro i
  cases Nat.lt_or_ge i E.length with
  | inl h => exact hE _ (nthD_mem [] E i h)
  | inr h =>
    have : ∀ (l : List Pol) (i : Nat), l.length ≤ i → nthD [] l i = [] := by
      intro l
      induction l with
      | nil => intro i _; cases i <;> rfl
      | cons x l ih =>
        intro i hi
        cases i with
        | zero => exact absurd hi (Nat.not_succ_le_zero _)
        | succ i => exact ih i (Nat.le_of_succ_le_succ hi)
    rw [this E i h]; exact W.Z0

theorem sumLin_Z {E : List Pol} (hE : AllZ W e E) : ∀ ts, W.Z (evP S e (sumLin E ts))
  | [] => W.Z0
  | t :: l => by
    show W.Z (evP S e (addP (mulP t.2 (nthD [] E t.1)) (sumLin E l)))
    rw [evP_add, evP_mul]
    exact W.Zadd _ _ (W.Zmul _ _ (nthD_Z W e hE t.1)) (sumLin_Z hE l)

theorem prodU_unit {us : List Pol} (hus : ∀ x, x ∈ us → ¬ W.Z (evP S e x)) :
    ∀ l, idxOK us.length l = true → ¬ W.Z (evP S e (prodU us l))
  | [], _ => by
    show ¬ W.Z (evP S e (cst 1))
    rw [evP_cst, S.ofInt_one]; exact W.Z1
  | i :: l, h => by
    have h1 := andT h
    show ¬ W.Z (evP S e (mulP (nthD [] us i) (prodU us l)))
    rw [evP_mul]
    exact W.U_mul (hus _ (nthD_mem [] us i (bltT h1.1))) (prodU_unit hus l h1.2)

theorem AllZ.append {E : List Pol} (hE : AllZ W e E) {g : Pol} (hg : W.Z (evP S e g)) :
    AllZ W e (E ++ [g]) := by
  intro x hx
  have : ∀ (l : List Pol), x ∈ l ++ [g] → x ∈ l ∨ x = g := by
    intro l
    induction l with
    | nil => intro h; cases h with
      | head => exact Or.inr rfl
      | tail _ h' => exact nomatch h'
    | cons y l ih => intro h; cases h with
      | head => exact Or.inl (List.Mem.head _)
      | tail _ h' => cases ih h' with
        | inl h'' => exact Or.inl (List.Mem.tail _ h'')
        | inr h'' => exact Or.inr h''
  cases this E hx with
  | inl h => exact hE x h
  | inr h => rw [h]; exact hg

theorem lastP_Z : ∀ {E : List Pol}, AllZ W e E → W.Z (evP S e (lastP E))
  | [], _ => W.Z0
  | [x], h => h x (List.Mem.head _)
  | x :: y :: l, h => lastP_Z (E := y :: l) (fun z hz => h z (List.Mem.tail _ hz))

theorem checkPath_sound {us : List Pol} (hus : ∀ x, x ∈ us → ¬ W.Z (evP S e x)) :
    ∀ (ops : List Op1) (E : List Pol), AllZ W e E → (∀ c, c ∈ pathCs ops → ¬ W.Z (S.ofInt c)) →
      checkPath us E ops = true → False
  | [], E, hE, _, h => by
    have h1 := lastP_Z W e hE
    rw [evP_eqB S e h, evP_cst, S.ofInt_one] at h1
    exact W.Z1 h1
  | .lin ts :: rest, E, hE, hc, h =>
    checkPath_sound hus rest _ (AllZ.append W e hE (sumLin_Z W e hE ts)) hc h
  | .dvs i c us' g :: rest, E, hE, hc, h => by
    have h1 := andT h
    have h2 := andT h1.2
    have hz := nthD_Z W e hE i
    rw [evP_eqB S e h1.1, evP_mul, evP_mul, evP_cst] at hz
    have hcu : ¬ W.Z (S.ofInt c) := hc c (List.Mem.head _)
    have hg : W.Z (evP S e g) :=
      W.Z_cancel (prodU_unit W e hus us' h2.1) (W.Z_cancel hcu hz)
    exact checkPath_sound hus rest _ (AllZ.append W e hE hg)
      (fun c' hc' => hc c' (List.Mem.tail _ hc')) h2.2

end

theorem csNZ_spec : ∀ {l : List Int}, csNZ l = true → ∀ c, c ∈ l → c ≠ 0
  | [], _, _, hc => nomatch hc
  | d :: l, h, c, hc => by
    have h1 := andT h
    cases hc with
    | head =>
      intro e0
      rw [e0] at h1
      exact absurd h1.1 (by decide)
    | tail _ hc' => exact csNZ_spec h1.2 c hc'

end LiftP
