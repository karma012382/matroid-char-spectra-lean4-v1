import LiftP.IntRes
set_option genInjectivity false
set_option genCtorIdx false
namespace LiftP

def det3Z (u v w : V3 Int) : Int :=
  u.x * (v.y * w.z - v.z * w.y) - u.y * (v.x * w.z - v.z * w.x) + u.z * (v.x * w.y - v.y * w.x)

def OnLine (C : Cfg) (i j k : Nat) : Prop := ∃ l, l ∈ C.lines ∧ i ∈ l ∧ j ∈ l ∧ k ∈ l

def Tri (C : Cfg) (i j k : Nat) : Prop := i < C.n ∧ j < C.n ∧ k < C.n ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k

def SRp (p : Nat) (C : Cfg) (P : Nat → V3 Int) : Prop :=
  ∀ i j k, Tri C i j k →
    (OnLine C i j k → (p : Int) ∣ det3Z (P i) (P j) (P k)) ∧
    (¬ OnLine C i j k → ¬ (p : Int) ∣ det3Z (P i) (P j) (P k))

def PEqp (p : Nat) (u v : V3 Int) : Prop :=
  ∃ a b : Int, ¬ (p : Int) ∣ a ∧ ¬ (p : Int) ∣ b ∧
    (p : Int) ∣ (a * u.x - b * v.x) ∧ (p : Int) ∣ (a * u.y - b * v.y) ∧ (p : Int) ∣ (a * u.z - b * v.z)

def Lift2 (p : Nat) (C : Cfg) (P : Nat → V3 Int) : Prop :=
  ∃ Q : Nat → V3 Int, (∀ i, i < C.n → PEqp p (Q i) (P i)) ∧
    ∀ i j k, Tri C i j k → OnLine C i j k → ((p * p : Nat) : Int) ∣ det3Z (Q i) (Q j) (Q k)

def FailsAt (p : Nat) (C : Cfg) : Prop := ∃ P, SRp p C P ∧ ¬ Lift2 p C P

def SRK {K : Type} (F : DField K) (C : Cfg) (P : Nat → V3 K) : Prop :=
  ∀ i j k, Tri C i j k →
    (OnLine C i j k → det3 F.toCR.op (P i) (P j) (P k) = F.zero) ∧
    (¬ OnLine C i j k → det3 F.toCR.op (P i) (P j) (P k) ≠ F.zero)

def Char0 {K : Type} (F : DField K) : Prop := ∀ n : Int, n ≠ 0 → F.ofInt n ≠ F.zero

def Empty0 (C : Cfg) : Prop := ∀ (K : Type) (F : DField K), Char0 F → ∀ P, ¬ SRK F C P

def Cg3N (N : Nat) (u v : V3 Int) : Prop :=
  (N : Int) ∣ (u.x - v.x) ∧ (N : Int) ∣ (u.y - v.y) ∧ (N : Int) ∣ (u.z - v.z)

def QAd (q : Nat) (C : Cfg) : Prop :=
  ∃ P : Nat → Nat → V3 Int,
    (∀ k i, i < C.n → Cg3N (q ^ k) (P (k+1) i) (P k i)) ∧
    (∀ k i j l, Tri C i j l → OnLine C i j l → ((q ^ k : Nat) : Int) ∣ det3Z (P k i) (P k j) (P k l)) ∧
    (∀ k i j l, Tri C i j l → ¬ OnLine C i j l → ¬ (q : Int) ∣ det3Z (P k i) (P k j) (P k l))

end LiftP
