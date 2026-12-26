import SignP.Relax
import SignP.Greedy
set_option genInjectivity false
set_option genCtorIdx false
namespace SignP
open LiftP DesignKit

inductive Ty where
  | O
  | A
  | B
  | C

inductive Cls where
  | Z
  | U
  | D12
  | D13
  | D23
  | T123
  | T132
  | T213
  | T231
  | T312
  | T321

def clsT : Ty → Ty → Ty → Cls
  | .O, .O, .O => .Z | .O, .O, .A => .Z | .O, .O, .B => .Z | .O, .O, .C => .Z
  | .O, .A, .O => .Z | .O, .A, .A => .Z | .O, .A, .B => .U | .O, .A, .C => .U
  | .O, .B, .O => .Z | .O, .B, .A => .U | .O, .B, .B => .Z | .O, .B, .C => .U
  | .O, .C, .O => .Z | .O, .C, .A => .U | .O, .C, .B => .U | .O, .C, .C => .Z
  | .A, .O, .O => .Z | .A, .O, .A => .Z | .A, .O, .B => .U | .A, .O, .C => .U
  | .A, .A, .O => .Z | .A, .A, .A => .Z | .A, .A, .B => .D12 | .A, .A, .C => .D12
  | .A, .B, .O => .U | .A, .B, .A => .D13 | .A, .B, .B => .D23 | .A, .B, .C => .T123
  | .A, .C, .O => .U | .A, .C, .A => .D13 | .A, .C, .B => .T132 | .A, .C, .C => .D23
  | .B, .O, .O => .Z | .B, .O, .A => .U | .B, .O, .B => .Z | .B, .O, .C => .U
  | .B, .A, .O => .U | .B, .A, .A => .D23 | .B, .A, .B => .D13 | .B, .A, .C => .T213
  | .B, .B, .O => .Z | .B, .B, .A => .D12 | .B, .B, .B => .Z | .B, .B, .C => .D12
  | .B, .C, .O => .U | .B, .C, .A => .T312 | .B, .C, .B => .D13 | .B, .C, .C => .D23
  | .C, .O, .O => .Z | .C, .O, .A => .U | .C, .O, .B => .U | .C, .O, .C => .Z
  | .C, .A, .O => .U | .C, .A, .A => .D23 | .C, .A, .B => .T231 | .C, .A, .C => .D13
  | .C, .B, .O => .U | .C, .B, .A => .T321 | .C, .B, .B => .D23 | .C, .B, .C => .D13
  | .C, .C, .O => .Z | .C, .C, .A => .D12 | .C, .C, .B => .D12 | .C, .C, .C => .Z

section
variable {R : Type} (S : CR R)

def vecT : Ty → R → V3 R
  | .O, _ => ⟨S.ofInt 0, S.ofInt 0, S.ofInt 1⟩
  | .A, a => ⟨S.ofInt 1, S.ofInt 0, a⟩
  | .B, b => ⟨S.ofInt 0, S.ofInt 1, b⟩
  | .C, c => ⟨S.ofInt 1, S.ofInt 1, c⟩
def vecE : Ty → E → V3 E
  | .O, _ => ⟨.c 0, .c 0, .c 1⟩
  | .A, a => ⟨.c 1, .c 0, a⟩
  | .B, b => ⟨.c 0, .c 1, b⟩
  | .C, c => ⟨.c 1, .c 1, c⟩

def holdsC : Cls → R → R → R → Prop
  | .Z, _, _, _ => True
  | .U, _, _, _ => False
  | .D12, a, b, _ => a = b
  | .D13, a, _, c => a = c
  | .D23, _, b, c => b = c
  | .T123, a, b, c => S.add a b = c
  | .T132, a, c, b => S.add a b = c
  | .T213, b, a, c => S.add a b = c
  | .T231, c, a, b => S.add a b = c
  | .T312, b, c, a => S.add a b = c
  | .T321, c, b, a => S.add a b = c

def exprC : Cls → E
  | .Z => .c 0
  | .U => .c 1
  | .D12 => .sub (.v 0) (.v 1)
  | .D13 => .sub (.v 0) (.v 2)
  | .D23 => .sub (.v 1) (.v 2)
  | .T123 => .sub (.add (.v 0) (.v 1)) (.v 2)
  | .T132 => .sub (.add (.v 0) (.v 2)) (.v 1)
  | .T213 => .sub (.add (.v 1) (.v 0)) (.v 2)
  | .T312 => .sub (.add (.v 2) (.v 0)) (.v 1)
  | .T231 => .sub (.add (.v 1) (.v 2)) (.v 0)
  | .T321 => .sub (.add (.v 2) (.v 1)) (.v 0)

noncomputable def sgT (t1 t2 t3 : Ty) : Bool :=
  zeroP (E.sub (det3 eop (vecE t1 (.v 0)) (vecE t2 (.v 1)) (vecE t3 (.v 2))) (exprC (clsT t1 t2 t3))).norm
noncomputable def sgT' (t1 t2 t3 : Ty) : Bool :=
  zeroP (E.sub (det3 eop (vecE t1 (.v 0)) (vecE t2 (.v 1)) (vecE t3 (.v 2))) (.neg (exprC (clsT t1 t2 t3)))).norm

theorem sg_all (t1 t2 t3 : Ty) : sgT t1 t2 t3 = true ∨ sgT' t1 t2 t3 = true := by
  cases t1 <;> cases t2 <;> cases t3 <;> first | exact Or.inl (by decide +kernel) | exact Or.inr (by decide +kernel)

theorem evR_vec (t1 t2 t3 : Ty) (a b c : R) :
    E.evR S (envR S.zero [a, b, c]) (det3 eop (vecE t1 (.v 0)) (vecE t2 (.v 1)) (vecE t3 (.v 2)))
      = det3 S.op (vecT S t1 a) (vecT S t2 b) (vecT S t3 c) := by
  cases t1 <;> cases t2 <;> cases t3 <;> rfl

theorem det_expr (t1 t2 t3 : Ty) (a b c : R) :
    det3 S.op (vecT S t1 a) (vecT S t2 b) (vecT S t3 c) = S.zero ↔
      E.evR S (envR S.zero [a, b, c]) (exprC (clsT t1 t2 t3)) = S.zero := by
  rw [← evR_vec]
  cases sg_all t1 t2 t3 with
  | inl h =>
    have e := ringR S (envR S.zero [a, b, c]) _ _ h
    exact ⟨fun h' => e.symm.trans h', fun h' => e.trans h'⟩
  | inr h =>
    have e := ringR S (envR S.zero [a, b, c]) _ _ h
    refine ⟨fun h' => ?_, fun h' => ?_⟩
    · have h1 : S.neg (E.evR S (envR S.zero [a, b, c]) (exprC (clsT t1 t2 t3))) = S.zero := e.symm.trans h'
      have h2 := congrArg S.neg h1
      rw [S.neg_neg, S.neg_zero] at h2; exact h2
    · have h1 : _ = S.neg (E.evR S (envR S.zero [a, b, c]) (exprC (clsT t1 t2 t3))) := e
      rw [h', S.neg_zero] at h1; exact h1

theorem sub_zero_iff (a b : R) : S.add a (S.neg b) = S.zero ↔ a = b :=
  ⟨fun h => S.eq_of_sub h, fun h => by rw [h]; exact S.add_neg b⟩

theorem det_cls (h1 : S.one ≠ S.zero) (t1 t2 t3 : Ty) (a b c : R) :
    det3 S.op (vecT S t1 a) (vecT S t2 b) (vecT S t3 c) = S.zero ↔ holdsC S (clsT t1 t2 t3) a b c := by
  refine Iff.trans (det_expr S t1 t2 t3 a b c) ?_
  cases clsT t1 t2 t3 with
  | Z => exact ⟨fun _ => trivial, fun _ => S.ofInt_zero⟩
  | U => exact ⟨fun h => h1 (S.ofInt_one.symm.trans h), fun h => h.elim⟩
  | D12 => exact sub_zero_iff S a b
  | D13 => exact sub_zero_iff S a c
  | D23 => exact sub_zero_iff S b c
  | T123 => exact sub_zero_iff S (S.add a b) c
  | T132 => exact sub_zero_iff S (S.add a c) b
  | T213 => exact sub_zero_iff S (S.add b a) c
  | T312 => exact sub_zero_iff S (S.add c a) b
  | T231 => exact sub_zero_iff S (S.add b c) a
  | T321 => exact sub_zero_iff S (S.add c b) a

end

inductive Cyc where
  | four (i j k : Nat)
  | two (i k : Nat)
  | mis (i k : Nat)

def Cyc.sz : Cyc → Nat
  | .four _ _ _ => 4
  | .two _ _ => 2
  | .mis _ _ => 2

structure Prog where
  K : Nat
  G : Nat
  cy : Nat → Cyc

inductive Lab where
  | O
  | A (m : Nat) (s : Bool)
  | B (g r : Nat)
  | C (g r : Nat)

def Lab.ty : Lab → Ty
  | .O => .O
  | .A _ _ => .A
  | .B _ _ => .B
  | .C _ _ => .C

def eqB2 : Bool → Bool → Bool
  | true, b => b
  | false, b => !b

def eqL (x y : Lab) : Bool := match x with
  | .O => match y with
    | .O => true
    | .A _ _ => false
    | .B _ _ => false
    | .C _ _ => false
  | .A m s => match y with
    | .O => false
    | .A m' s' => Nat.beq m m' && eqB2 s s'
    | .B _ _ => false
    | .C _ _ => false
  | .B g r => match y with
    | .O => false
    | .A _ _ => false
    | .B g' r' => Nat.beq g g' && Nat.beq r r'
    | .C _ _ => false
  | .C g r => match y with
    | .O => false
    | .A _ _ => false
    | .B _ _ => false
    | .C g' r' => Nat.beq g g' && Nat.beq r r'

def incC (c : Cyc) (r r' m : Nat) (s : Bool) : Bool := match c with
  | .four i j k => match r with
    | 0 => match r' with
      | 0 => Nat.beq m i && s
      | 1 => false
      | 2 => false
      | _+3 => Nat.beq m j && !s
    | 1 => match r' with
      | 0 => Nat.beq m k && s
      | 1 => Nat.beq m j && s
      | _+2 => false
    | 2 => match r' with
      | 0 => false
      | 1 => Nat.beq m 0 && s
      | 2 => Nat.beq m k && !s
      | _+3 => false
    | _+3 => match r' with
      | 0 => false
      | 1 => false
      | 2 => Nat.beq m i && !s
      | _+3 => Nat.beq m 0 && !s
  | .two i k => match r with
    | 0 => match r' with
      | 0 => Nat.beq m i && s
      | _+1 => Nat.beq m i && !s
    | _+1 => match r' with
      | 0 => Nat.beq m k && s
      | _+1 => Nat.beq m k && !s
  | .mis i k => match r with
    | 0 => match r' with
      | 0 => Nat.beq m i && s
      | _+1 => false
    | _+1 => match r' with
      | 0 => Nat.beq m k && s
      | _+1 => Nat.beq m k && !s

def inc (P : Prog) (a b c : Lab) : Bool := match a with
  | .O => false
  | .B _ _ => false
  | .C _ _ => false
  | .A m s => match b with
    | .O => false
    | .A _ _ => false
    | .C _ _ => false
    | .B g r => match c with
      | .O => false
      | .A _ _ => false
      | .B _ _ => false
      | .C g' r' => Nat.beq g g' && incC (P.cy g) r r' m s

def nbC (P : Prog) (x y z : Lab) : Cls → Bool
  | .Z => true
  | .U => false
  | .D12 => eqL x y
  | .D13 => eqL x z
  | .D23 => eqL y z
  | .T123 => inc P x y z
  | .T132 => inc P x z y
  | .T213 => inc P y x z
  | .T231 => inc P y z x
  | .T312 => inc P z x y
  | .T321 => inc P z y x
def nbL (P : Prog) (x y z : Lab) : Bool := nbC P x y z (clsT x.ty y.ty z.ty)

def Lab.ok (P : Prog) : Lab → Prop
  | .O => True
  | .A m _ => m < P.K
  | .B g r => g < P.G ∧ r < (P.cy g).sz
  | .C g r => g < P.G ∧ r < (P.cy g).sz

theorem beq_comm' (i j : Nat) : Nat.beq i j = Nat.beq j i := by
  cases h : Nat.beq i j with
  | true => rw [Nat.eq_of_beq_eq_true h, beq_refl']
  | false => exact (nbeqF (Ne.symm (Nat.ne_of_beq_eq_false h))).symm

theorem eqL_refl : ∀ x, eqL x x = true
  | .O => rfl
  | .A m s => by show (Nat.beq m m && eqB2 s s) = true; rw [beq_refl']; cases s <;> rfl
  | .B g r => by show (Nat.beq g g && Nat.beq r r) = true; rw [beq_refl', beq_refl']; rfl
  | .C g r => by show (Nat.beq g g && Nat.beq r r) = true; rw [beq_refl', beq_refl']; rfl

theorem eqB2_eq : ∀ {s s' : Bool}, eqB2 s s' = true → s = s'
  | true, true, _ => rfl
  | false, false, _ => rfl
  | true, false, h => Bool.noConfusion h
  | false, true, h => Bool.noConfusion h

theorem eqL_eq {x y : Lab} (h : eqL x y = true) : x = y := by
  cases x with
  | O => cases y with
    | O => rfl
    | A _ _ => exact Bool.noConfusion h
    | B _ _ => exact Bool.noConfusion h
    | C _ _ => exact Bool.noConfusion h
  | A m s => cases y with
    | O => exact Bool.noConfusion h
    | B _ _ => exact Bool.noConfusion h
    | C _ _ => exact Bool.noConfusion h
    | A m' s' =>
      have h1 := andT h
      rw [Nat.eq_of_beq_eq_true h1.1, eqB2_eq h1.2]
  | B g r => cases y with
    | O => exact Bool.noConfusion h
    | A _ _ => exact Bool.noConfusion h
    | C _ _ => exact Bool.noConfusion h
    | B g' r' =>
      have h1 := andT h
      rw [Nat.eq_of_beq_eq_true h1.1, Nat.eq_of_beq_eq_true h1.2]
  | C g r => cases y with
    | O => exact Bool.noConfusion h
    | A _ _ => exact Bool.noConfusion h
    | B _ _ => exact Bool.noConfusion h
    | C g' r' =>
      have h1 := andT h
      rw [Nat.eq_of_beq_eq_true h1.1, Nat.eq_of_beq_eq_true h1.2]

theorem eqL_comm (x y : Lab) : eqL x y = eqL y x := by
  cases h : eqL x y with
  | true => rw [eqL_eq h, eqL_refl]
  | false => cases h' : eqL y x with
    | false => rfl
    | true => rw [eqL_eq h', eqL_refl] at h; exact Bool.noConfusion h

theorem nb12 (P : Prog) (x y z : Lab) : nbL P y x z = nbL P x y z := by
  cases x <;> cases y <;> cases z <;> first | rfl | exact eqL_comm (.A _ _) (.A _ _) | exact eqL_comm (.B _ _) (.B _ _) | exact eqL_comm (.C _ _) (.C _ _)
theorem nb23 (P : Prog) (x y z : Lab) : nbL P x z y = nbL P x y z := by
  cases x <;> cases y <;> cases z <;> first | rfl | exact eqL_comm (.A _ _) (.A _ _) | exact eqL_comm (.B _ _) (.B _ _) | exact eqL_comm (.C _ _) (.C _ _)
theorem nb_same (P : Prog) (x z : Lab) : nbL P x x z = true := by
  cases x <;> cases z <;> first | rfl | exact eqL_refl (.A _ _) | exact eqL_refl (.B _ _) | exact eqL_refl (.C _ _)

def sameLine (x y : Lab) : Prop := match x, y with
  | .A _ _, .A _ _ => True
  | .B _ _, .B _ _ => True
  | .C _ _, .C _ _ => True
  | .O, _ => False
  | .A _ _, .O => False
  | .A _ _, .B _ _ => False
  | .A _ _, .C _ _ => False
  | .B _ _, .O => False
  | .B _ _, .A _ _ => False
  | .B _ _, .C _ _ => False
  | .C _ _, .O => False
  | .C _ _, .A _ _ => False
  | .C _ _, .B _ _ => False

section
variable {R : Type} (S : CR R) (P : Prog) (κ : Lab → R)

def vecL (x : Lab) : V3 R := vecT S x.ty (κ x)

structure Weak : Prop where
  one : S.one ≠ S.zero
  inj : ∀ x y, x.ok P → y.ok P → sameLine x y → κ x = κ y → x = y
  col : ∀ m s g r g' r', (Lab.A m s).ok P → (Lab.B g r).ok P → (Lab.C g' r').ok P →
    inc P (.A m s) (.B g r) (.C g' r') = true → S.add (κ (.A m s)) (κ (.B g r)) = κ (.C g' r')

structure Exact : Prop extends Weak S P κ where
  non : ∀ m s g r g' r', (Lab.A m s).ok P → (Lab.B g r).ok P → (Lab.C g' r').ok P →
    inc P (.A m s) (.B g r) (.C g' r') = false → S.add (κ (.A m s)) (κ (.B g r)) ≠ κ (.C g' r')

variable {S P κ}

theorem Weak.zero (H : Weak S P κ) {x y z : Lab} (hx : x.ok P) (hy : y.ok P) (hz : z.ok P)
    (h : nbL P x y z = true) : det3 S.op (vecL S κ x) (vecL S κ y) (vecL S κ z) = S.zero := by
  refine (det_cls S H.one _ _ _ _ _ _).2 ?_
  have eq : ∀ {u v : Lab}, eqL u v = true → κ u = κ v := fun h => congrArg κ (eqL_eq h)
  cases x <;> cases y <;> cases z <;>
    first
    | exact trivial
    | exact Bool.noConfusion h
    | exact eq h
    | exact H.col _ _ _ _ _ _ hx hy hz h
    | exact H.col _ _ _ _ _ _ hx hz hy h
    | exact H.col _ _ _ _ _ _ hy hx hz h
    | exact H.col _ _ _ _ _ _ hy hz hx h
    | exact H.col _ _ _ _ _ _ hz hx hy h
    | exact H.col _ _ _ _ _ _ hz hy hx h

theorem Exact.nonzero (H : Exact S P κ) {x y z : Lab} (hx : x.ok P) (hy : y.ok P) (hz : z.ok P)
    (h : nbL P x y z = false) : det3 S.op (vecL S κ x) (vecL S κ y) (vecL S κ z) ≠ S.zero := by
  intro h0
  have h1 := (det_cls S H.one _ _ _ _ _ _).1 h0
  have ne : ∀ {u v : Lab}, u = v → eqL u v = false → False := fun e h => by
    rw [e, eqL_refl] at h; exact Bool.noConfusion h
  cases x <;> cases y <;> cases z <;>
    first
    | exact Bool.noConfusion h
    | exact h1
    | exact ne (H.inj _ _ hx hy trivial h1) h
    | exact ne (H.inj _ _ hx hz trivial h1) h
    | exact ne (H.inj _ _ hy hz trivial h1) h
    | exact H.non _ _ _ _ _ _ hx hy hz h h1
    | exact H.non _ _ _ _ _ _ hx hz hy h h1
    | exact H.non _ _ _ _ _ _ hy hx hz h h1
    | exact H.non _ _ _ _ _ _ hy hz hx h h1
    | exact H.non _ _ _ _ _ _ hz hx hy h h1
    | exact H.non _ _ _ _ _ _ hz hy hx h h1

end
end SignP
