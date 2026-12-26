import SignP.Axis2
set_option genInjectivity false
set_option genCtorIdx false
namespace Spectrum
open SignP LiftP DesignKit

def HasChar {K : Type} (F : DField K) (c : Nat) : Prop := ∀ m : Int, F.ofInt m = F.zero ↔ ∃ z : Int, m = c * z

def CharIn {n : Nat} (M : Mat3 n) (c : Nat) : Prop := ∃ (K : Type) (F : DField K), HasChar F c ∧ RepOver F M

def CharSet {n : Nat} (M : Mat3 n) (P : List Nat) : Prop := ∀ c, CharIn M c ↔ c ∈ P

def prodL : List Nat → Nat
  | [] => 1
  | p :: l => p * prodL l

end Spectrum
