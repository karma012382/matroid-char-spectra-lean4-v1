import LiftP.Modes
set_option genInjectivity false
set_option genCtorIdx false
namespace LiftP
open DesignKit

section
variable {R : Type} (S : CR R)

theorem det_exp  (u : V3 R) (v : V3 R) (w : V3 R) (a : V3 R) (b : V3 R) (d : V3 R) (c : R) :
    det3 S.op (vadd S.op u (smul S.op c a)) (vadd S.op v (smul S.op c b)) (vadd S.op w (smul S.op c d)) = S.op.add (det3 S.op u v w) (S.op.mul c (S.op.add (S.op.add (det3 S.op a (vadd S.op v (smul S.op c b)) (vadd S.op w (smul S.op c d))) (det3 S.op u b (vadd S.op w (smul S.op c d)))) (det3 S.op u v d))) :=
  ringR S (envR S.zero (flat2 [u, v, w, a, b, d] [c])) (det3 eop (vadd eop (vE 0) (smul eop (E.v 18) (vE 3))) (vadd eop (vE 1) (smul eop (E.v 18) (vE 4))) (vadd eop (vE 2) (smul eop (E.v 18) (vE 5)))) (eop.add (det3 eop (vE 0) (vE 1) (vE 2)) (eop.mul (E.v 18) (eop.add (eop.add (det3 eop (vE 3) (vadd eop (vE 1) (smul eop (E.v 18) (vE 4))) (vadd eop (vE 2) (smul eop (E.v 18) (vE 5)))) (det3 eop (vE 0) (vE 4) (vadd eop (vE 2) (smul eop (E.v 18) (vE 5))))) (det3 eop (vE 0) (vE 1) (vE 5))))) (by decide +kernel)

theorem dot_smul  (u : V3 R) (w : V3 R) (c : R) :
    dot S.op u (smul S.op c w) = S.op.mul c (dot S.op u w) :=
  ringR S (envR S.zero (flat2 [u, w] [c])) (dot eop (vE 0) (smul eop (E.v 6) (vE 1))) (eop.mul (E.v 6) (dot eop (vE 0) (vE 1))) (by decide +kernel)

theorem dot_vadd  (u : V3 R) (v : V3 R) (w : V3 R)  :
    dot S.op u (vadd S.op v w) = S.op.add (dot S.op u v) (dot S.op u w) :=
  ringR S (envR S.zero (flat2 [u, v, w] [])) (dot eop (vE 0) (vadd eop (vE 1) (vE 2))) (eop.add (dot eop (vE 0) (vE 1)) (dot eop (vE 0) (vE 2))) (by decide +kernel)

end

def ite0 (b : Bool) (v : Int) : Int :=
  match b with
  | true => v
  | false => 0

def ite0' (b : Bool) (x y : Int) : Int :=
  match b with
  | true => x
  | false => y

def vaddIf (b : Bool) (v w : V3 Int) : V3 Int :=
  match b with
  | true => vadd intCR.op v w
  | false => w

def lfEval (ε : Nat → V3 Int) : List (Nat × V3 Int) → Int
  | [] => 0
  | x :: L => dot intCR.op (ε x.1) x.2 + lfEval ε L

def vz : V3 Int := ⟨0, 0, 0⟩

def grp : List (Nat × V3 Int) → Nat → V3 Int
  | [], _ => vz
  | x :: L, i => vaddIf (Nat.beq x.1 i) x.2 (grp L i)

def sumN (g : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => sumN g n + g n

theorem sumN_congr {g h : Nat → Int} : ∀ {n}, (∀ i, i < n → g i = h i) → sumN g n = sumN h n
  | 0, _ => rfl
  | n+1, hh => by
    show sumN g n + g n = sumN h n + h n
    rw [sumN_congr (fun i hi => hh i (Nat.lt_trans hi (Nat.lt_succ_self n))), hh n (Nat.lt_succ_self n)]

theorem sumN_add (g h : Nat → Int) : ∀ n, sumN (fun i => g i + h i) n = sumN g n + sumN h n
  | 0 => rfl
  | n+1 => by
    show sumN (fun i => g i + h i) n + (g n + h n) = (sumN g n + g n) + (sumN h n + h n)
    rw [sumN_add g h n]
    exact zadd_add_add_comm _ _ _ _

theorem sumN_zero {g : Nat → Int} : ∀ {n}, (∀ i, i < n → g i = 0) → sumN g n = 0
  | 0, _ => rfl
  | n+1, hh => by
    show sumN g n + g n = 0
    rw [sumN_zero (fun i hi => hh i (Nat.lt_trans hi (Nat.lt_succ_self n))), hh n (Nat.lt_succ_self n)]
    rfl

theorem sumN_ite (c : Nat → Int) {j : Nat} : ∀ {n}, j < n → sumN (fun i => ite0 (Nat.beq j i) (c i)) n = c j
  | 0, hj => absurd hj (Nat.not_lt_zero j)
  | n+1, hj => by
    show sumN (fun i => ite0 (Nat.beq j i) (c i)) n + ite0 (Nat.beq j n) (c n) = c j
    cases lt_cases_succ hj with
    | inl hl =>
      rw [sumN_ite c hl]
      cases hb : Nat.beq j n with
      | true => exact absurd (Nat.eq_of_beq_eq_true hb) (Nat.ne_of_lt hl)
      | false => exact zadd_zero (c j)
    | inr he =>
      subst he
      have h0 : sumN (fun i => ite0 (Nat.beq j i) (c i)) j = 0 := by
        apply sumN_zero
        intro i hi
        cases hb : Nat.beq j i with
        | true => exact absurd (Nat.eq_of_beq_eq_true hb) (Nat.ne_of_gt hi)
        | false => rfl
      rw [h0, beq_refl']
      exact zzero_add (c j)

theorem dot_vz (u : V3 Int) : dot intCR.op u vz = 0 := by
  show u.x * 0 + u.y * 0 + u.z * 0 = 0
  rw [zmul_zero, zmul_zero, zmul_zero]; rfl

theorem grp_eval (ε : Nat → V3 Int) {n : Nat} : ∀ (L : List (Nat × V3 Int)), (∀ x, x ∈ L → x.1 < n) →
    lfEval ε L = sumN (fun i => dot intCR.op (ε i) (grp L i)) n
  | [], _ => (sumN_zero (fun i _ => dot_vz (ε i))).symm
  | x :: L, hL => by
    have ih := grp_eval ε L (fun y hy => hL y (List.Mem.tail _ hy))
    have e1 : sumN (fun i => dot intCR.op (ε i) (grp (x :: L) i)) n
        = sumN (fun i => ite0 (Nat.beq x.1 i) (dot intCR.op (ε i) x.2) + dot intCR.op (ε i) (grp L i)) n := by
      apply sumN_congr
      intro i _
      show dot intCR.op (ε i) (vaddIf (Nat.beq x.1 i) x.2 (grp L i)) = _
      cases Nat.beq x.1 i with
      | true => exact dot_vadd intCR (ε i) x.2 (grp L i)
      | false => exact (zzero_add _).symm
    have e2 := sumN_add (fun i => ite0 (Nat.beq x.1 i) (dot intCR.op (ε i) x.2))
      (fun i => dot intCR.op (ε i) (grp L i)) n
    have e3 := sumN_ite (fun i => dot intCR.op (ε i) x.2) (hL x (List.Mem.head _))
    show dot intCR.op (ε x.1) x.2 + lfEval ε L = _
    rw [e1, e2, e3, ih]

theorem lfEval_app (ε : Nat → V3 Int) : ∀ (L M : List (Nat × V3 Int)), lfEval ε (L ++ M) = lfEval ε L + lfEval ε M
  | [], M => (zzero_add _).symm
  | x :: L, M => by
    show dot intCR.op (ε x.1) x.2 + lfEval ε (L ++ M) = (dot intCR.op (ε x.1) x.2 + lfEval ε L) + lfEval ε M
    rw [lfEval_app ε L M, zadd_assoc]

theorem cg_dot0 {p : Nat} {u v : V3 Int} (hx : Cg p v.x 0) (hy : Cg p v.y 0) (hz : Cg p v.z 0) :
    Cg p (dot intCR.op u v) 0 :=
  cg_zero_add (cg_zero_add (cg_zero_mul u.x hx) (cg_zero_mul u.y hy)) (cg_zero_mul u.z hz)

def grpOK (p n : Nat) (L : List (Nat × V3 Int)) : Bool :=
  allN (fun i => dvdB p (grp L i).x && (dvdB p (grp L i).y && dvdB p (grp L i).z)) n

theorem grp_zero {p : Nat} (hp0 : 0 < p) (ε : Nat → V3 Int) {L : List (Nat × V3 Int)} {n : Nat}
    (h : grpOK p n L = true) : ∀ m, m ≤ n → Cg p (sumN (fun i => dot intCR.op (ε i) (grp L i)) m) 0
  | 0, _ => Cg.refl p 0
  | m+1, hm => by
    have hm' : m < n := hm
    have h1 := andT (allN_spec h m hm')
    have h2 := andT h1.2
    exact cg_zero_add (grp_zero hp0 ε h m (Nat.le_of_lt hm'))
      (cg_dot0 (dvdB_true hp0 h1.1) (dvdB_true hp0 h2.1) (dvdB_true hp0 h2.2))

abbrev FRow := Nat × Nat × Nat × Int × Int

def rowL (P : Nat → V3 Int) (t : FRow) : List (Nat × V3 Int) :=
  [(t.1, smul intCR.op t.2.2.2.1 (cross intCR.op (P t.2.1) (P t.2.2.1))),
   (t.2.1, smul intCR.op t.2.2.2.1 (cross intCR.op (P t.2.2.1) (P t.1))),
   (t.2.2.1, smul intCR.op t.2.2.2.1 (cross intCR.op (P t.1) (P t.2.1)))]

def allL (P : Nat → V3 Int) : List FRow → List (Nat × V3 Int)
  | [] => []
  | t :: T => rowL P t ++ allL P T

def sumYR : List FRow → Int
  | [] => 0
  | t :: T => t.2.2.2.1 * t.2.2.2.2 + sumYR T

def intEqB (a b : Int) : Bool := isZ (a - b)

theorem intEqB_eq {a b : Int} (h : intEqB a b = true) : a = b := zeq_of_sub (isZ_eq h)

def rowOK (p : Nat) (C : Cfg) (P : Nat → V3 Int) (t : FRow) : Bool :=
  colT C t.1 t.2.1 t.2.2.1 && intEqB (det3Z (P t.1) (P t.2.1) (P t.2.2.1)) ((p : Int) * t.2.2.2.2)

def rowsOK (p : Nat) (C : Cfg) (P : Nat → V3 Int) : List FRow → Bool
  | [] => true
  | t :: T => rowOK p C P t && rowsOK p C P T

theorem rowsOK_mem {p : Nat} {C : Cfg} {P : Nat → V3 Int} : ∀ {T : List FRow}, rowsOK p C P T = true →
    ∀ t, t ∈ T → rowOK p C P t = true
  | [], _, _, ht => nomatch ht
  | s :: T, h, t, ht => by
    have h1 := andT h
    cases ht with
    | head => exact h1.1
    | tail _ ht' => exact rowsOK_mem h1.2 t ht'

theorem allL_idx {C : Cfg} {P : Nat → V3 Int} {p : Nat} : ∀ {T : List FRow}, rowsOK p C P T = true →
    ∀ x, x ∈ allL P T → x.1 < C.n
  | [], _, _, hx => nomatch hx
  | t :: T, h, x, hx => by
    have h1 := andT h
    have tr := trOK_spec (andT (andT h1.1).1).1
    have hmem : ∀ (A B : List (Nat × V3 Int)), x ∈ A ++ B → x ∈ A ∨ x ∈ B := by
      intro A B
      induction A with
      | nil => intro h'; exact Or.inr h'
      | cons y A ih =>
        intro h'
        cases h' with
        | head => exact Or.inl (List.Mem.head _)
        | tail _ h'' => cases ih h'' with
          | inl a => exact Or.inl (List.Mem.tail _ a)
          | inr b => exact Or.inr b
    cases hmem _ _ hx with
    | inl ha =>
      cases ha with
      | head => exact tr.hi
      | tail _ ha => cases ha with
        | head => exact tr.hj
        | tail _ ha => cases ha with
          | head => exact tr.hk
          | tail _ ha => exact nomatch ha
    | inr hb => exact allL_idx h1.2 x hb

def farkasB (p : Nat) (C : Cfg) (pts : List (V3 Int)) (T : List FRow) : Bool :=
  rowsOK p C (ptL pts) T && (grpOK p C.n (allL (ptL pts) T) && !dvdB p (sumYR T))

def Sexp (P ε : Nat → V3 Int) (c : Int) (i j k : Nat) : Int :=
  intCR.op.add (intCR.op.add
    (det3 intCR.op (ε i) (vadd intCR.op (P j) (smul intCR.op c (ε j))) (vadd intCR.op (P k) (smul intCR.op c (ε k))))
    (det3 intCR.op (P i) (ε j) (vadd intCR.op (P k) (smul intCR.op c (ε k)))))
    (det3 intCR.op (P i) (P j) (ε k))

def Lam (P ε : Nat → V3 Int) (i j k : Nat) : Int :=
  intCR.op.add (intCR.op.add (det3 intCR.op (ε i) (P j) (P k)) (det3 intCR.op (P i) (ε j) (P k)))
    (det3 intCR.op (P i) (P j) (ε k))

theorem cg_cancel {p : Nat} (hp0 : 0 < p) {m : Int} (h : Cg (p * p) ((p : Int) * m) 0) : Cg p m 0 := by
  obtain ⟨z, hz⟩ := h
  refine ⟨z, ?_⟩
  rw [zsub0]
  apply zmul_left_cancel (zcast_ne_zero hp0)
  rw [zsub0] at hz
  rw [hz]
  exact zmul_assoc (p : Int) (p : Int) z

theorem add_of_sub {a b c : Int} (h : a - b = c) : a = b + c :=
  lc1 h 1 (ring3 a b c (fun a b c => a - (b + c)) (fun a b c => 1 * ((a - b) - c)) rfl)

theorem farkas_core {p : Nat} (hp : IsPrime p) {C : Cfg} {pts : List (V3 Int)} {T : List FRow}
    (hB : farkasB p C pts T = true) (X : Nat → V3 Int)
    (hX : ∀ i, i < C.n → Cg p (X i).x (ptL pts i).x ∧ Cg p (X i).y (ptL pts i).y ∧ Cg p (X i).z (ptL pts i).z)
    (hD : ∀ t, t ∈ T → Cg (p * p) (det3Z (X t.1) (X t.2.1) (X t.2.2.1)) 0) : False := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hp.1
  let W := resP p hp
  let P := ptL pts
  have h1 := andT hB
  have h2 := andT h1.2
  let ε : Nat → V3 Int := fun i =>
    ⟨exdiv ((X i).x - (P i).x) p, exdiv ((X i).y - (P i).y) p, exdiv ((X i).z - (P i).z) p⟩
  have cgd : ∀ {a b : Int}, Cg p a b → Cg p (a - b) 0 := fun {a b} h => by
    obtain ⟨z, hz⟩ := h; exact ⟨z, by rw [zsub0]; exact hz⟩
  have hXe : ∀ i, i < C.n → X i = vadd intCR.op (P i) (smul intCR.op (p : Int) (ε i)) := by
    intro i hi
    have c := hX i hi
    exact V3.ext' (add_of_sub (exdiv_spec hp0 (cgd c.1)))
      (add_of_sub (exdiv_spec hp0 (cgd c.2.1))) (add_of_sub (exdiv_spec hp0 (cgd c.2.2)))
  have hW3 : ∀ i, i < C.n → W.Cg3 (X i) (P i) := fun i hi =>
    ⟨cgW hp (hX i hi).1, cgW hp (hX i hi).2.1, cgW hp (hX i hi).2.2⟩

  have hrow : ∀ t, t ∈ T → Cg p (t.2.2.2.1 * t.2.2.2.2 + lfEval ε (rowL P t)) 0 := by
    intro t ht
    obtain ⟨i, j, k, y, r⟩ := t
    have hr := andT (rowsOK_mem h1.1 _ ht)
    have hr1 : colT C i j k = true := hr.1
    have tr := trOK_spec (andT hr1).1
    have hdet : det3Z (P i) (P j) (P k) = (p : Int) * r := intEqB_eq hr.2
    have hD' : Cg (p * p) (det3Z (X i) (X j) (X k)) 0 := hD _ ht
    rw [det3Z_eq, hXe i tr.hi, hXe j tr.hj, hXe k tr.hk, det_exp] at hD'
    rw [det3Z_eq] at hdet
    rw [hdet] at hD'
    have hD2 : Cg (p * p) (intCR.op.add ((p : Int) * r) (intCR.op.mul (p : Int) (Sexp P ε (p : Int) i j k))) 0 := hD'
    have hS : Cg p (r + Sexp P ε (p : Int) i j k) 0 := by
      apply cg_cancel hp0
      rw [zmul_add]; exact hD2
    have cj : W.Cg3 (vadd intCR.op (P j) (smul intCR.op (p:Int) (ε j))) (P j) := by
      rw [← hXe j tr.hj]; exact hW3 j tr.hj
    have ck : W.Cg3 (vadd intCR.op (P k) (smul intCR.op (p:Int) (ε k))) (P k) := by
      rw [← hXe k tr.hk]; exact hW3 k tr.hk
    have hSL : W.Cg (Sexp P ε (p : Int) i j k) (Lam P ε i j k) :=
      Res.Cg.add W (Res.Cg.add W (Res.Cg_det W (Res.Cg3.rfl' W _) cj ck)
        (Res.Cg_det W (Res.Cg3.rfl' W _) (Res.Cg3.rfl' W _) ck)) (Res.Cg.rfl' W _)
    have hRL : Cg p (r + Lam P ε i j k) 0 :=
      Cg.trans (Cg.add (Cg.refl p r) (Cg.symm (cgW' hp hSL))) hS
    have hyR := cg_zero_mul y hRL
    have hL : lfEval ε (rowL P (i, j, k, y, r)) = y * Lam P ε i j k := by
      show dot intCR.op (ε i) (smul intCR.op y (cross intCR.op (P j) (P k)))
        + (dot intCR.op (ε j) (smul intCR.op y (cross intCR.op (P k) (P i)))
        + (dot intCR.op (ε k) (smul intCR.op y (cross intCR.op (P i) (P j))) + 0)) = _
      rw [dot_smul intCR, dot_smul intCR, dot_smul intCR, zadd_zero]
      show y * det3 intCR.op (ε i) (P j) (P k) + (y * det3 intCR.op (ε j) (P k) (P i)
        + y * det3 intCR.op (ε k) (P i) (P j)) = _
      rw [det_cyc intCR (P i) (ε j) (P k), det_cyc intCR (P j) (ε k) (P i), det_cyc intCR (P i) (P j) (ε k)]
      show _ = y * (det3 intCR.op (ε i) (P j) (P k) + det3 intCR.op (P i) (ε j) (P k) + det3 intCR.op (P i) (P j) (ε k))
      rw [zmul_add, zmul_add, zadd_assoc]
    show Cg p (y * r + lfEval ε (rowL P (i, j, k, y, r))) 0
    rw [hL, ← zmul_add]
    exact hyR

  have hsum : ∀ (U : List FRow), (∀ t, t ∈ U → t ∈ T) → Cg p (sumYR U + lfEval ε (allL P U)) 0 := by
    intro U
    induction U with
    | nil => intro _; exact Cg.refl p 0
    | cons t U ih =>
      intro hU
      have a := hrow t (hU t (List.Mem.head _))
      have b := ih (fun s hs => hU s (List.Mem.tail _ hs))
      have e : sumYR (t :: U) + lfEval ε (allL P (t :: U))
          = (t.2.2.2.1 * t.2.2.2.2 + lfEval ε (rowL P t)) + (sumYR U + lfEval ε (allL P U)) := by
        show (t.2.2.2.1 * t.2.2.2.2 + sumYR U) + lfEval ε (rowL P t ++ allL P U) = _
        rw [lfEval_app]
        exact zadd_add_add_comm _ _ _ _
      rw [e]; exact cg_zero_add a b
  have hall := hsum T (fun t ht => ht)
  have hg := grp_zero hp0 ε h2.1 C.n (Nat.le_refl _)
  rw [← grp_eval ε (allL P T) (allL_idx h1.1)] at hg
  have hy : Cg p (sumYR T) 0 := by
    have := Cg.trans (Cg.add (Cg.refl p (sumYR T)) (Cg.symm hg)) hall
    rw [zadd_zero] at this
    exact this
  exact dvdB_false hp0 (notT h2.2) hy

theorem fin_choice {Rl : Nat → Int → Prop} : ∀ (n : Nat), (∀ i, i < n → ∃ x, Rl i x) →
    ∃ L : Nat → Int, ∀ i, i < n → Rl i (L i)
  | 0, _ => ⟨fun _ => 0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | n+1, h => by
    obtain ⟨L, hL⟩ := fin_choice n (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n)))
    obtain ⟨x, hx⟩ := h n (Nat.lt_succ_self n)
    refine ⟨fun i => ite0' (Nat.beq i n) x (L i), fun i hi => ?_⟩
    cases lt_cases_succ hi with
    | inl hl =>
      cases hb : Nat.beq i n with
      | true => exact absurd (Nat.eq_of_beq_eq_true hb) (Nat.ne_of_lt hl)
      | false => show Rl i (ite0' (Nat.beq i n) x (L i)); rw [hb]; exact hL i hl
    | inr he =>
      subst he
      show Rl i (ite0' (Nat.beq i i) x (L i)); rw [beq_refl']; exact hx

theorem farkas_noLift {p : Nat} (hp : IsPrime p) {C : Cfg} {pts : List (V3 Int)} {T : List FRow}
    (hB : farkasB p C pts T = true) : ¬ Lift2 p C (ptL pts) := by
  intro ⟨Q, hPE, hcol⟩
  let W := resP p hp
  let P := ptL pts
  have hl : ∀ i, i < C.n → ∃ la : Int, Cg p (la * (Q i).x) (P i).x ∧ Cg p (la * (Q i).y) (P i).y ∧
      Cg p (la * (Q i).z) (P i).z := by
    intro i hi
    obtain ⟨a, b, _, hb, hx, hy, hz⟩ := hPE i hi
    obtain ⟨be, hbe⟩ := resP_inv hp b (fun h => hb (cg_zero_iff_r h))
    have one : ∀ (q u : Int), Cg p (a * q - b * u) 0 → Cg p ((be * a) * q) u := by
      intro q u h
      have e : (be * a) * q - u = be * (a * q - b * u) + (b * be - 1) * u :=
        ring5 be a q u b (fun be a q u b => (be * a) * q - u) (fun be a q u b => be * (a * q - b * u) + (b * be - 1) * u) rfl
      obtain ⟨z1, hz1⟩ := cg_zero_mul be h
      obtain ⟨z2, hz2⟩ := cg_zero_mul u hbe
      refine ⟨z1 + z2, ?_⟩
      rw [zsub0] at hz1 hz2
      rw [e, zmul_comm (b * be - 1) u, hz1, hz2, zmul_add]
    exact ⟨be * a, one _ _ (cg_zero_iff_l hx), one _ _ (cg_zero_iff_l hy), one _ _ (cg_zero_iff_l hz)⟩
  obtain ⟨L, hL⟩ := fin_choice C.n hl
  let X : Nat → V3 Int := fun i => smul intCR.op (L i) (Q i)
  refine farkas_core hp hB X (fun i hi => hL i hi) ?_
  intro t ht
  have hr := andT (rowsOK_mem (andT hB).1 t ht)
  have hc := andT hr.1
  have tr := trOK_spec hc.1
  have hq := hcol t.1 t.2.1 t.2.2.1 ⟨tr.hi, tr.hj, tr.hk, tr.ij, tr.ik, tr.jk⟩ (colB_iff_t hc.2)
  show Cg (p * p) (det3Z (smul intCR.op (L t.1) (Q t.1)) (smul intCR.op (L t.2.1) (Q t.2.1))
    (smul intCR.op (L t.2.2.1) (Q t.2.2.1))) 0
  rw [det3Z_eq, det_smul, ← det3Z_eq]
  exact cg_zero_mul _ (cg_zero_iff_l hq)

end LiftP
