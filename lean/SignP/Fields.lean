import SignP.Basic
set_option genInjectivity false
set_option genCtorIdx false
namespace SignP
open LiftP DesignKit

section
variable {p : Nat}

def pi' (hp : 0 < p) (a : Int) : Fin p := ⟨resN p a, (resN_spec hp a).2⟩

theorem pi_eq (hp : 0 < p) {a b : Int} (h : Cg p a b) : pi' hp a = pi' hp b :=
  Fin.eq_of_val_eq (cg_eq (resN_spec hp a).2 (resN_spec hp b).2
    (Cg.trans (Cg.symm (resN_spec hp a).1) (Cg.trans h (resN_spec hp b).1)))

theorem pi_cg (hp : 0 < p) {a b : Int} (h : pi' hp a = pi' hp b) : Cg p a b := by
  have e : resN p a = resN p b := congrArg Fin.val h
  have h1 := (resN_spec hp a).1
  rw [e] at h1
  exact Cg.trans h1 (Cg.symm (resN_spec hp b).1)

theorem pi_val (hp : 0 < p) (x : Fin p) : pi' hp (x.val : Int) = x :=
  Fin.eq_of_val_eq (cg_eq (resN_spec hp (x.val : Int)).2 x.isLt (Cg.symm (resN_spec hp (x.val : Int)).1))

theorem val_pi (hp : 0 < p) (a : Int) : Cg p ((pi' hp a).val : Int) a := Cg.symm (resN_spec hp a).1

def zadd' (hp : 0 < p) (x y : Fin p) : Fin p := pi' hp ((x.val : Int) + y.val)
def zmul' (hp : 0 < p) (x y : Fin p) : Fin p := pi' hp ((x.val : Int) * y.val)
def zneg' (hp : 0 < p) (x : Fin p) : Fin p := pi' hp (-(x.val : Int))

theorem zadd_pi (hp : 0 < p) (a b : Int) : zadd' hp (pi' hp a) (pi' hp b) = pi' hp (a + b) :=
  pi_eq hp (Cg.add (val_pi hp a) (val_pi hp b))
theorem zmul_pi (hp : 0 < p) (a b : Int) : zmul' hp (pi' hp a) (pi' hp b) = pi' hp (a * b) :=
  pi_eq hp (Cg.mul (val_pi hp a) (val_pi hp b))
theorem zneg_pi (hp : 0 < p) (a : Int) : zneg' hp (pi' hp a) = pi' hp (-a) := by
  apply pi_eq hp
  have h := Cg.mul (Cg.refl p (-1)) (val_pi hp a)
  rw [zneg_mul, zneg_mul, Int.one_mul, Int.one_mul] at h
  exact h

def ZpCR (hp : 0 < p) : CR (Fin p) where
  add := zadd' hp
  mul := zmul' hp
  neg := zneg' hp
  zero := pi' hp 0
  one := pi' hp 1
  ofInt := pi' hp
  add_assoc a b c := by
    rw [← pi_val hp a, ← pi_val hp b, ← pi_val hp c, zadd_pi, zadd_pi, zadd_pi, zadd_pi, zadd_assoc]
  add_comm a b := by rw [← pi_val hp a, ← pi_val hp b, zadd_pi, zadd_pi, zadd_comm]
  add_zero a := by rw [← pi_val hp a, zadd_pi, zadd_zero]
  add_neg a := by rw [← pi_val hp a, zneg_pi, zadd_pi, zadd_neg]
  mul_assoc a b c := by
    rw [← pi_val hp a, ← pi_val hp b, ← pi_val hp c, zmul_pi, zmul_pi, zmul_pi, zmul_pi, zmul_assoc]
  mul_comm a b := by rw [← pi_val hp a, ← pi_val hp b, zmul_pi, zmul_pi, zmul_comm]
  mul_one a := by rw [← pi_val hp a, zmul_pi, zmul_one]
  mul_add a b c := by
    rw [← pi_val hp a, ← pi_val hp b, ← pi_val hp c, zadd_pi, zmul_pi, zmul_pi, zmul_pi, zadd_pi, zmul_add]
  ofInt_add a b := (zadd_pi hp a b).symm
  ofInt_mul a b := (zmul_pi hp a b).symm
  ofInt_one := rfl

theorem ppos {p : Nat} (hp : IsPrime p) : 0 < p := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hp.1

def Zp (p : Nat) (hp : IsPrime p) : DField (Fin p) where
  toCR := ZpCR (ppos hp)
  dec a := fin_dec a _
  inv a ha := by
    have hz : ¬ Cg p (a.val : Int) 0 := fun h => ha (by
      have := pi_eq (ppos hp) h
      rw [pi_val] at this; exact this)
    obtain ⟨b, hb⟩ := resP_inv hp _ hz
    refine ⟨pi' (ppos hp) b, ?_⟩
    show zmul' (ppos hp) a (pi' (ppos hp) b) = pi' (ppos hp) 1
    rw [← pi_val (ppos hp) a, zmul_pi]
    apply pi_eq
    have h2 := Cg.add hb (Cg.refl p 1)
    rw [zzero_add] at h2
    have e : ∀ t : Int, t - 1 + 1 = t := fun t => ring1 t (fun t => .add (.sub t (.c 1)) (.c 1)) (fun t => t) rfl
    rw [e] at h2; exact h2
  one_ne h := resP_one hp (pi_cg (ppos hp) h)

theorem Zp_ofInt (hp : IsPrime p) (a : Int) : (Zp p hp).ofInt a = (Zp p hp).zero ↔ Cg p a 0 :=
  ⟨pi_cg (ppos hp), pi_eq (ppos hp)⟩

theorem Zp_char (hp : IsPrime p) : (Zp p hp).ofInt p = (Zp p hp).zero := (Zp_ofInt hp p).2 (cg_self p)

theorem Zp_card (hp : IsPrime p) : HasCard (Fin p) p :=
  ⟨fun i => pi' (ppos hp) (i : Int), fun _ _ hi hj e => cg_eq hi hj (pi_cg (ppos hp) e),
    fun a => ⟨a.val, a.isLt, pi_val (ppos hp) a⟩⟩

end

structure Pr (K : Type) where
  x : K
  y : K

theorem Pr.ext' {K : Type} {u v : Pr K} (hx : u.x = v.x) (hy : u.y = v.y) : u = v := by
  cases u; cases v; cases hx; cases hy; rfl

section
variable {K : Type} (S : CR K)

def qmul {A : Type} (o : Op A) (a : A) (u v : Pr A) : Pr A :=
  ⟨o.add (o.mul u.x v.x) (o.mul a (o.mul u.y v.y)),
   o.add (o.add (o.mul u.x v.y) (o.mul u.y v.x)) (o.mul u.y v.y)⟩
def qadd {A : Type} (o : Op A) (u v : Pr A) : Pr A := ⟨o.add u.x v.x, o.add u.y v.y⟩
def qneg {A : Type} (o : Op A) (u : Pr A) : Pr A := ⟨o.neg u.x, o.neg u.y⟩
def pE (i : Nat) : Pr E := ⟨.v (2*i+1), .v (2*i+2)⟩
def flatP {R : Type} (a : R) : List (Pr R) → List R
  | [] => []
  | u :: l => u.x :: u.y :: flatP a l
def envP (a : K) (l : List (Pr K)) : Nat → K := envR S.zero (a :: flatP a l)

theorem q_assoc (a : K) (u v w : Pr K) : qmul S.op a (qmul S.op a u v) w = qmul S.op a u (qmul S.op a v w) :=
  Pr.ext'
    (ringR S (envP S a [u, v, w]) (qmul eop (.v 0) (qmul eop (.v 0) (pE 0) (pE 1)) (pE 2)).x
      (qmul eop (.v 0) (pE 0) (qmul eop (.v 0) (pE 1) (pE 2))).x (by decide +kernel))
    (ringR S (envP S a [u, v, w]) (qmul eop (.v 0) (qmul eop (.v 0) (pE 0) (pE 1)) (pE 2)).y
      (qmul eop (.v 0) (pE 0) (qmul eop (.v 0) (pE 1) (pE 2))).y (by decide +kernel))
theorem q_comm (a : K) (u v : Pr K) : qmul S.op a u v = qmul S.op a v u :=
  Pr.ext'
    (ringR S (envP S a [u, v]) (qmul eop (.v 0) (pE 0) (pE 1)).x (qmul eop (.v 0) (pE 1) (pE 0)).x (by decide +kernel))
    (ringR S (envP S a [u, v]) (qmul eop (.v 0) (pE 0) (pE 1)).y (qmul eop (.v 0) (pE 1) (pE 0)).y (by decide +kernel))
theorem q_add (a : K) (u v w : Pr K) :
    qmul S.op a u (qadd S.op v w) = qadd S.op (qmul S.op a u v) (qmul S.op a u w) :=
  Pr.ext'
    (ringR S (envP S a [u, v, w]) (qmul eop (.v 0) (pE 0) (qadd eop (pE 1) (pE 2))).x
      (qadd eop (qmul eop (.v 0) (pE 0) (pE 1)) (qmul eop (.v 0) (pE 0) (pE 2))).x (by decide +kernel))
    (ringR S (envP S a [u, v, w]) (qmul eop (.v 0) (pE 0) (qadd eop (pE 1) (pE 2))).y
      (qadd eop (qmul eop (.v 0) (pE 0) (pE 1)) (qmul eop (.v 0) (pE 0) (pE 2))).y (by decide +kernel))

def QCR (a : K) : CR (Pr K) where
  add := qadd S.op
  mul := qmul S.op a
  neg := qneg S.op
  zero := ⟨S.zero, S.zero⟩
  one := ⟨S.one, S.zero⟩
  ofInt n := ⟨S.ofInt n, S.zero⟩
  add_assoc u v w := Pr.ext' (S.add_assoc _ _ _) (S.add_assoc _ _ _)
  add_comm u v := Pr.ext' (S.add_comm _ _) (S.add_comm _ _)
  add_zero u := Pr.ext' (S.add_zero _) (S.add_zero _)
  add_neg u := Pr.ext' (S.add_neg _) (S.add_neg _)
  mul_assoc := q_assoc S a
  mul_comm := q_comm S a
  mul_one u := Pr.ext'
    (by show S.add (S.mul u.x S.one) (S.mul a (S.mul u.y S.zero)) = u.x
        rw [S.mul_zero, S.mul_zero, S.mul_one, S.add_zero])
    (by show S.add (S.add (S.mul u.x S.zero) (S.mul u.y S.one)) (S.mul u.y S.zero) = u.y
        rw [S.mul_zero, S.mul_zero, S.mul_one, S.add_zero, S.zero_add])
  mul_add := q_add S a
  ofInt_add m n := Pr.ext' (S.ofInt_add m n) (S.add_zero _).symm
  ofInt_mul m n := Pr.ext'
    (by show S.ofInt (m * n) = S.add (S.mul (S.ofInt m) (S.ofInt n)) (S.mul a (S.mul S.zero S.zero))
        rw [S.mul_zero, S.mul_zero, S.add_zero, S.ofInt_mul])
    (by show S.zero = S.add (S.add (S.mul (S.ofInt m) S.zero) (S.mul S.zero (S.ofInt n))) (S.mul S.zero S.zero)
        rw [S.mul_zero, S.mul_zero, S.zero_mul, S.add_zero, S.add_zero])
  ofInt_one := Pr.ext' S.ofInt_one rfl

def nm (a : K) (u : Pr K) : K := S.op.sub (S.add (S.mul u.x u.x) (S.mul u.x u.y)) (S.mul a (S.mul u.y u.y))

theorem q_conj_x (a c : K) (u : Pr K) :
    (qmul S.op a u ⟨S.mul (S.add u.x u.y) c, S.neg (S.mul u.y c)⟩).x = S.mul (nm S a u) c :=
  ringR S (envR S.zero [a, u.x, u.y, c])
    (qmul eop (.v 0) ⟨.v 1, .v 2⟩ ⟨.mul (.add (.v 1) (.v 2)) (.v 3), .neg (.mul (.v 2) (.v 3))⟩).x
    (.mul (eop.sub (.add (.mul (.v 1) (.v 1)) (.mul (.v 1) (.v 2))) (.mul (.v 0) (.mul (.v 2) (.v 2)))) (.v 3))
    (by decide +kernel)
theorem q_conj_y (a c : K) (u : Pr K) :
    (qmul S.op a u ⟨S.mul (S.add u.x u.y) c, S.neg (S.mul u.y c)⟩).y = S.ofInt 0 :=
  ringR S (envR S.zero [a, u.x, u.y, c])
    (qmul eop (.v 0) ⟨.v 1, .v 2⟩ ⟨.mul (.add (.v 1) (.v 2)) (.v 3), .neg (.mul (.v 2) (.v 3))⟩).y (.c 0) (by decide +kernel)

theorem nm_root (a c : K) (u : Pr K) :
    S.op.sub (S.op.sub (S.mul (S.neg (S.mul u.x c)) (S.neg (S.mul u.x c))) (S.neg (S.mul u.x c))) a
      = S.add (S.mul (nm S a u) (S.mul c c))
          (S.add (S.mul (S.op.sub (S.mul u.y c) S.one) (S.mul a (S.add (S.mul u.y c) S.one)))
            (S.neg (S.mul (S.op.sub (S.mul u.y c) S.one) (S.mul u.x c)))) := by
  have h := ringR S (envR S.zero [a, u.x, u.y, c])
    (eop.sub (eop.sub (.mul (.neg (.mul (.v 1) (.v 3))) (.neg (.mul (.v 1) (.v 3)))) (.neg (.mul (.v 1) (.v 3)))) (.v 0))
    (.add (.mul (eop.sub (.add (.mul (.v 1) (.v 1)) (.mul (.v 1) (.v 2))) (.mul (.v 0) (.mul (.v 2) (.v 2)))) (.mul (.v 3) (.v 3)))
      (.add (.mul (eop.sub (.mul (.v 2) (.v 3)) (.c 1)) (.mul (.v 0) (.add (.mul (.v 2) (.v 3)) (.c 1))))
        (.neg (.mul (eop.sub (.mul (.v 2) (.v 3)) (.c 1)) (.mul (.v 1) (.v 3)))))) (by decide +kernel)
  have e : S.ofInt 1 = S.one := S.ofInt_one
  rw [← e]; exact h

end

section
variable {K : Type} (F : DField K)

def fw (w : K) : K := F.toCR.op.sub (F.mul w w) w

def QExt (a : K) (h : ∀ w, fw F w ≠ a) : DField (Pr K) where
  toCR := QCR F.toCR a
  dec u := by
    cases F.dec u.x with
    | inr hx => exact Or.inr (fun e => hx (congrArg Pr.x e))
    | inl hx => cases F.dec u.y with
      | inr hy => exact Or.inr (fun e => hy (congrArg Pr.y e))
      | inl hy => exact Or.inl (Pr.ext' hx hy)
  inv u hu := by
    have hn : nm F.toCR a u ≠ F.zero := by
      intro h0
      cases F.dec u.y with
      | inl hy =>
        apply hu
        have hx : F.mul u.x u.x = F.zero := by
          have h1 : F.toCR.op.sub (F.add (F.mul u.x u.x) (F.mul u.x u.y)) (F.mul a (F.mul u.y u.y)) = F.zero := h0
          rw [hy, F.toCR.mul_zero, F.toCR.mul_zero, F.toCR.mul_zero, F.toCR.add_zero] at h1
          have h2 : F.add (F.mul u.x u.x) (F.neg F.zero) = F.zero := h1
          rw [F.toCR.neg_zero, F.toCR.add_zero] at h2; exact h2
        exact Pr.ext' ((F.mul_eq_zero hx).elim id id) hy
      | inr hy =>
        obtain ⟨c, hc⟩ := F.inv _ hy
        apply h (F.neg (F.mul u.x c))
        apply F.toCR.eq_of_sub
        have e := nm_root F.toCR a c u
        have s0 : F.toCR.op.sub (F.mul u.y c) F.one = F.zero := by rw [hc]; exact F.toCR.add_neg _
        rw [h0, s0, F.toCR.zero_mul, F.toCR.zero_mul, F.toCR.zero_mul, F.toCR.neg_zero, F.toCR.add_zero,
          F.toCR.add_zero] at e
        exact e
    obtain ⟨c, hc⟩ := F.inv _ hn
    refine ⟨⟨F.mul (F.add u.x u.y) c, F.neg (F.mul u.y c)⟩, Pr.ext' ?_ ?_⟩
    · exact (q_conj_x F.toCR a c u).trans hc
    · exact (q_conj_y F.toCR a c u).trans F.toCR.ofInt_zero
  one_ne e := F.one_ne (congrArg Pr.x e)

def dvm (q : Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | i+1 => bif Nat.blt ((dvm q i).2 + 1) q then ((dvm q i).1, (dvm q i).2 + 1) else ((dvm q i).1 + 1, 0)

theorem dvm_spec {q : Nat} (hq : 0 < q) : ∀ i, i = q * (dvm q i).1 + (dvm q i).2 ∧ (dvm q i).2 < q
  | 0 => ⟨rfl, hq⟩
  | i+1 => by
    have ih := dvm_spec hq i
    have e : dvm q (i+1) = bif Nat.blt ((dvm q i).2 + 1) q then ((dvm q i).1, (dvm q i).2 + 1)
      else ((dvm q i).1 + 1, 0) := rfl
    cases hb : Nat.blt ((dvm q i).2 + 1) q with
    | true =>
      rw [e, hb]
      exact ⟨congrArg Nat.succ ih.1, bltT hb⟩
    | false =>
      rw [e, hb]
      refine ⟨?_, hq⟩
      have h1 : (dvm q i).2 + 1 = q := by
        refine Nat.le_antisymm ih.2 ?_
        cases Nat.lt_or_ge ((dvm q i).2 + 1) q with
        | inr h => exact h
        | inl h => exact absurd (Nat.ble_eq_true_of_le h) (fun h' => btf h' hb)
      show i + 1 = q * (dvm q i).1 + q
      have h2 := congrArg Nat.succ ih.1
      exact h2.trans (congrArg (fun t => q * (dvm q i).1 + t) h1)

theorem pair_card {q : Nat} (h : HasCard K q) : HasCard (Pr K) (q * q) := by
  obtain ⟨e, hinj, hsur⟩ := h
  refine ⟨fun i => ⟨e (dvm q i).1, e (dvm q i).2⟩, ?_, ?_⟩
  · intro i j hi hj he
    have hq : 0 < q := by
      cases q with
      | zero => rw [Nat.zero_mul] at hi; exact absurd hi (Nat.not_lt_zero _)
      | succ q => exact Nat.succ_pos q
    have si := dvm_spec hq i
    have sj := dvm_spec hq j
    have lt : ∀ k, k < q * q → (dvm q k).1 < q := fun k hk => by
      cases Nat.lt_or_ge (dvm q k).1 q with
      | inl h => exact h
      | inr h =>
        have h1 : q * q ≤ k := Nat.le_trans (Nat.mul_le_mul_left q h)
          (Nat.le_trans (Nat.le_add_right _ (dvm q k).2) (Nat.le_of_eq (dvm_spec hq k).1.symm))
        exact absurd hk (Nat.not_lt_of_le h1)
    have h1 := hinj _ _ (lt i hi) (lt j hj) (congrArg Pr.x he)
    have h2 := hinj _ _ si.2 sj.2 (congrArg Pr.y he)
    have h3 := si.1
    rw [h1, h2] at h3
    exact h3.trans sj.1.symm
  · intro a
    obtain ⟨i, hi, h1⟩ := hsur a.x
    obtain ⟨j, hj, h2⟩ := hsur a.y
    have hq : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
    refine ⟨q * i + j, ?_, ?_⟩
    · have : q * i + j < q * (i + 1) := Nat.add_lt_add_left hj _
      exact Nat.lt_of_lt_of_le this (Nat.mul_le_mul_left q hi)
    · have s := dvm_spec hq (q * i + j)
      have d := divmod_unique s.2 hj s.1.symm
      show (⟨e (dvm q (q * i + j)).1, e (dvm q (q * i + j)).2⟩ : Pr K) = a
      rw [d.1, d.2, h1, h2]

theorem no_root {q : Nat} (h : HasCard K q) : ∃ a, ∀ w, fw F w ≠ a := by
  obtain ⟨e, hinj, hsur⟩ := h
  have hd : ∀ i, (∃ j, j < q ∧ fw F (e j) = e i) ∨ (∀ j, j < q → fw F (e j) ≠ e i) := fun i => by
    have h1 : ∀ j, fw F (e j) ≠ e i ∨ fw F (e j) = e i := fun j => by
      cases F.dec (F.toCR.op.sub (fw F (e j)) (e i)) with
      | inl h0 => exact Or.inr (F.toCR.eq_of_sub h0)
      | inr h0 => exact Or.inl (fun h' => h0 (by rw [h']; exact F.toCR.add_neg _))
    cases dec_all h1 q with
    | inl h2 => exact Or.inr h2
    | inr h2 => exact Or.inl h2
  cases dec_all hd q with
  | inr h1 =>
    obtain ⟨i, _, hi⟩ := h1
    refine ⟨e i, fun w hw => ?_⟩
    obtain ⟨j, hj, ej⟩ := hsur w
    exact hi j hj (by rw [ej]; exact hw)
  | inl h1 =>
    exfalso
    obtain ⟨s, hs⟩ := fchoice 0 q h1
    have sinj : ∀ i j, i < q → j < q → s i = s j → i = j := fun i j hi hj hij => by
      apply hinj i j hi hj
      rw [← (hs i hi).2, ← (hs j hj).2, hij]
    obtain ⟨i0, hi0, e0⟩ := hsur F.zero
    obtain ⟨i1, hi1, e1⟩ := hsur F.one
    obtain ⟨k0, hk0, s0⟩ := perm_surj (fun i hi => (hs i hi).1) sinj hi0
    obtain ⟨uK, hk1, s1⟩ := perm_surj (fun i hi => (hs i hi).1) sinj hi1
    have f0 := (hs k0 hk0).2
    have f1 := (hs uK hk1).2
    rw [s0, e0] at f0
    rw [s1, e1] at f1
    have z0 : fw F F.zero = F.zero := by
      show F.add (F.mul F.zero F.zero) (F.neg F.zero) = F.zero
      rw [F.toCR.mul_zero, F.toCR.neg_zero, F.toCR.add_zero]
    have z1 : fw F F.one = F.zero := by
      show F.add (F.mul F.one F.one) (F.neg F.one) = F.zero
      rw [F.toCR.mul_one, F.toCR.add_neg]
    rw [z0] at f0
    rw [z1] at f1
    have k01 : k0 = uK := hinj k0 uK hk0 hk1 (f0.symm.trans f1)
    have : i0 = i1 := by rw [← s0, ← s1, k01]
    exact F.one_ne (by rw [← e1, ← this, e0])

end

theorem sq_big {p : Nat} (h2 : 2 ≤ p) : ∀ k, k < p ^ (2 ^ k)
  | 0 => by
    show 0 < p ^ 1
    rw [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; exact Nat.lt_of_lt_of_le (Nat.succ_pos 1) h2
  | k+1 => by
    have ih := sq_big h2 k
    have e : p ^ (2 ^ (k+1)) = p ^ (2 ^ k) * p ^ (2 ^ k) := by
      show p ^ (2 ^ k * 2) = _
      rw [Nat.mul_two]; exact pow_add' p _ _
    rw [e]
    have h1 : 1 ≤ p ^ (2^k) := Nat.lt_of_le_of_lt (Nat.zero_le _) ih
    have hge : 2 ≤ p ^ (2^k) := by
      cases k with
      | zero => show 2 ≤ p ^ 1; rw [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; exact h2
      | succ k => exact Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))) (Nat.le_of_lt_succ (Nat.succ_lt_succ ih))
    exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt ih (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right h1)
      (Nat.le_of_eq (Nat.mul_two _).symm))) (Nat.mul_le_mul_left _ hge)
where
  pow_add' (p a : Nat) : ∀ b, p ^ (a + b) = p ^ a * p ^ b
    | 0 => (Nat.mul_one _).symm
    | b+1 => by
      show p ^ (a + b) * p = p ^ a * (p ^ b * p)
      rw [pow_add' p a b, nmul_assoc]

theorem tower {p : Nat} (hp : IsPrime p) : ∀ k, ∃ (K : Type) (F : DField K),
    HasCard K (p ^ (2 ^ k)) ∧ F.ofInt p = F.zero
  | 0 => ⟨Fin p, Zp p hp, by
      have e : p ^ (2 ^ 0) = p := by show p ^ 1 = p; rw [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      rw [e]; exact Zp_card hp, Zp_char hp⟩
  | k+1 => by
    obtain ⟨K, F, hc, h0⟩ := tower hp k
    obtain ⟨a, ha⟩ := no_root F hc
    refine ⟨Pr K, QExt F a ha, ?_, ?_⟩
    · have e : p ^ (2 ^ (k+1)) = p ^ (2 ^ k) * p ^ (2 ^ k) := by
        show p ^ (2 ^ k * 2) = _
        rw [Nat.mul_two]; exact sq_big.pow_add' p _ _
      rw [e]; exact pair_card hc
    · show (⟨F.ofInt p, F.zero⟩ : Pr K) = ⟨F.zero, F.zero⟩
      rw [h0]

theorem HasCard.atLeast {K : Type} {q m : Nat} (h : HasCard K q) (hm : m ≤ q) : AtLeast K m := by
  obtain ⟨e, h1, _⟩ := h
  exact ⟨e, fun i j hi hj => h1 i j (Nat.lt_of_lt_of_le hi hm) (Nat.lt_of_lt_of_le hj hm)⟩

theorem exists_big {p : Nat} (hp : IsPrime p) (N : Nat) : ∃ (k : Nat) (K : Type) (F : DField K),
    N < p ^ (2 ^ k) ∧ HasCard K (p ^ (2 ^ k)) ∧ F.ofInt p = F.zero := by
  obtain ⟨K, F, hc, h0⟩ := tower hp N
  exact ⟨N, K, F, sq_big hp.1 N, hc, h0⟩

end SignP
