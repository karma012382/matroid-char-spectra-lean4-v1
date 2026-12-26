import LiftP.Modes
set_option genInjectivity false
set_option genCtorIdx false
namespace SignP
open LiftP DesignKit

structure Mat3 (n : Nat) where
  B : Fin n → Fin n → Fin n → Prop
  swap12 : ∀ {x y z}, B x y z → B y x z
  swap23 : ∀ {x y z}, B x y z → B x z y
  ne12 : ∀ {x y z}, B x y z → x ≠ y

  nonempty : ∃ x y z, B x y z

  exch : ∀ {x y z a b c}, B x y z → B a b c → B a y z ∨ B b y z ∨ B c y z

def Simple {n : Nat} (M : Mat3 n) : Prop := ∀ x y, x ≠ y → ∃ z, M.B x y z

def RepOver {K : Type} (F : DField K) {n : Nat} (M : Mat3 n) : Prop :=
  ∃ v : Fin n → V3 K, ∀ x y z, M.B x y z ↔ det3 F.toCR.op (v x) (v y) (v z) ≠ F.zero

def GPSign (s1 s2 s3 : Int) : Prop :=
  (s1 = 0 ∧ s2 = 0 ∧ s3 = 0) ∨ ((s1 = 1 ∨ s2 = 1 ∨ s3 = 1) ∧ (s1 = -1 ∨ s2 = -1 ∨ s3 = -1))

structure IsChirotope {n : Nat} (M : Mat3 n) (χ : Fin n → Fin n → Fin n → Int) : Prop where
  vals : ∀ x y z, χ x y z = -1 ∨ χ x y z = 0 ∨ χ x y z = 1
  alt12 : ∀ x y z, χ y x z = -(χ x y z)
  alt23 : ∀ x y z, χ x z y = -(χ x y z)
  supp : ∀ x y z, M.B x y z ↔ χ x y z ≠ 0
  gp : ∀ x a b c d, GPSign (χ x a b * χ x c d) (-(χ x a c * χ x b d)) (χ x a d * χ x b c)

def Orientable {n : Nat} (M : Mat3 n) : Prop := ∃ χ, IsChirotope M χ

def HasCard (K : Type) (q : Nat) : Prop :=
  ∃ e : Nat → K, (∀ i j, i < q → j < q → e i = e j → i = j) ∧ ∀ a, ∃ i, i < q ∧ e i = a

def AtLeast (K : Type) (q : Nat) : Prop :=
  ∃ e : Nat → K, ∀ i j, i < q → j < q → e i = e j → i = j

def CharOnly (p q : Nat) {n : Nat} (M : Mat3 n) : Prop :=
  (∀ (K : Type) (F : DField K), RepOver F M → F.ofInt p = F.zero) ∧
  (∃ (K : Type) (F : DField K), HasCard K q ∧ F.ofInt p = F.zero ∧ RepOver F M)

end SignP
