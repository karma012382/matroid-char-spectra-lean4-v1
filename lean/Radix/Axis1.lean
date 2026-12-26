import Radix.Config
import Radix.Data.W1
import Radix.Data.W2
import Radix.Data.W3
import Radix.Data.W4
import Radix.Data.W5
import Radix.Data.W6
set_option genInjectivity false
set_option genCtorIdx false
namespace Radix
open LiftP DesignKit

structure Wit (p : Nat) (C : Cfg) (n : Nat) : Prop where
  prime : IsPrime p
  simple : Simple C
  empty0 : Empty0 C
  real : ∃ P, SRp p C P
  count : C.n = n
  only : ∀ l, IsPrime l → (∃ P, SRp l C P) → l = p

theorem Wit.q44s {p n : Nat} {C : Cfg} (h : Wit p C n) : Q44S p C := ⟨h.simple, h.empty0, h.real⟩

def key2 (v : V3 Int) : Nat := (resN 2 v.x * 2 + resN 2 v.y) * 2 + resN 2 v.z

theorem two_split {a b a' b' : Nat} (hb : b < 2) (hb' : b' < 2) (h : a * 2 + b = a' * 2 + b') : a = a' ∧ b = b' := by
  have e1 : ∀ x y : Nat, y < 2 → x * 2 + y = 2 * x + y := fun x y _ => by nring [x, y]
  rw [e1 a b hb, e1 a' b' hb'] at h
  exact divmod_unique hb hb' h

theorem simple_two {C : Cfg} (hs : Simple C) {P : Nat → V3 Int} (h : SRp 2 C P) : C.n ≤ 8 := by
  have hd := hs.distinct prime2 h
  have r : ∀ a, resN 2 a < 2 := fun a => (resN_spec p2pos a).2
  apply pigeon (fun i => key2 (P i))
  · intro i _
    have h1 := r (P i).x; have h2 := r (P i).y; have h3 := r (P i).z
    show (resN 2 (P i).x * 2 + resN 2 (P i).y) * 2 + resN 2 (P i).z < 8
    generalize resN 2 (P i).x = a at h1 ⊢
    generalize resN 2 (P i).y = b at h2 ⊢
    generalize resN 2 (P i).z = c at h3 ⊢
    lin [a, b, c] using h1, h1, h1, h1, h2, h2, h3
  · intro i j hi hj e
    have e1 := two_split (r _) (r _) e
    have e2 := two_split (r _) (r _) e1.1
    cases Nat.decEq i j with
    | isTrue h => exact h
    | isFalse hn =>
      refine absurd ?_ (hd i j hi hj hn)
      have key : ∀ a c : Int, resN 2 a = resN 2 c → Cg 2 a c := fun a c e => by
        have h1 := (resN_spec p2pos a).1
        rw [e] at h1
        exact Cg.trans h1 (Cg.symm (resN_spec p2pos c).1)
      exact PEqp_of_eq prime2 (key _ _ e2.1) (key _ _ e2.2) (key _ _ e1.2)

theorem wit_of {p n : Nat} {C : Cfg} {c : ECert} {w : List (V3 Int)} (hp : primeB p = true) (hs : simpleB C = true)
    (hc : c.ok C = true) (hw : srB p C w = true) (hn : C.n = n) (h8 : 8 < n)
    (hf : ∀ l, memN l (flat c.fss) = true → l = 2 ∨ l = p) : Wit p C n := by
  have pp := primeB_spec hp
  refine ⟨pp, simpleB_spec hs, ECert.empty0 hc, ⟨_, srB_sound (Nat.lt_of_lt_of_le (Nat.succ_pos 1) pp.1) hw⟩, hn, ?_⟩
  intro l hl ⟨P, hP⟩
  cases hm : memN l (flat c.fss) with
  | false => exact absurd hP (ECert.noSRp hc hl hm P)
  | true =>
    cases hf l hm with
    | inr e => exact e
    | inl e =>
      rw [e] at hP
      have h2 := simple_two (simpleB_spec hs) hP
      rw [hn] at h2
      exact absurd h2 (Nat.not_le_of_lt h8)

def all2p (p : Nat) : List Nat → Bool
  | [] => true
  | x :: l => (Nat.beq x 2 || Nat.beq x p) && all2p p l

theorem all2p_spec {p : Nat} : ∀ {l : List Nat}, all2p p l = true → ∀ x, memN x l = true → x = 2 ∨ x = p
  | [], _, _, h => absurd h (fun e => Bool.noConfusion e)
  | y :: l, h, x, hx => by
    have h1 := andT h
    cases memN_cons hx with
    | inr h2 => exact all2p_spec h1.2 x h2
    | inl e =>
      rw [e]
      cases orT h1.1 with
      | inl h3 => exact .inl (Nat.eq_of_beq_eq_true h3)
      | inr h3 => exact .inr (Nat.eq_of_beq_eq_true h3)

theorem wit7 : Wit 7 cW7 11 := wit_of (by decide +kernel) smW7 okW7 srW7 rfl (ltB rfl) (all2p_spec rfl)
theorem wit11 : Wit 11 cW11 11 := wit_of (by decide +kernel) smW11 okW11 srW11 rfl (ltB rfl) (all2p_spec rfl)
theorem wit13 : Wit 13 cW13 11 := wit_of (by decide +kernel) smW13 okW13 srW13 rfl (ltB rfl) (all2p_spec rfl)
theorem wit17 : Wit 17 cW17 11 := wit_of (by decide +kernel) smW17 okW17 srW17 rfl (ltB rfl) (all2p_spec rfl)
theorem wit19 : Wit 19 cW19 11 := wit_of (by decide +kernel) smW19 okW19 srW19 rfl (ltB rfl) (all2p_spec rfl)
theorem wit23 : Wit 23 cW23 11 := wit_of (by decide +kernel) smW23 okW23 srW23 rfl (ltB rfl) (all2p_spec rfl)
theorem wit29 : Wit 29 cW29 12 := wit_of (by decide +kernel) smW29 okW29 srW29 rfl (ltB rfl) (all2p_spec rfl)
theorem wit31 : Wit 31 cW31 12 := wit_of (by decide +kernel) smW31 okW31 srW31 rfl (ltB rfl) (all2p_spec rfl)
theorem wit37 : Wit 37 cW37 12 := wit_of (by decide +kernel) smW37 okW37 srW37 rfl (ltB rfl) (all2p_spec rfl)
theorem wit41 : Wit 41 cW41 12 := wit_of (by decide +kernel) smW41 okW41 srW41 rfl (ltB rfl) (all2p_spec rfl)
theorem wit43 : Wit 43 cW43 12 := wit_of (by decide +kernel) smW43 okW43 srW43 rfl (ltB rfl) (all2p_spec rfl)
theorem wit47 : Wit 47 cW47 12 := wit_of (by decide +kernel) smW47 okW47 srW47 rfl (ltB rfl) (all2p_spec rfl)
theorem wit53 : Wit 53 cW53 12 := wit_of (by decide +kernel) smW53 okW53 srW53 rfl (ltB rfl) (all2p_spec rfl)
theorem wit59 : Wit 59 cW59 12 := wit_of (by decide +kernel) smW59 okW59 srW59 rfl (ltB rfl) (all2p_spec rfl)
theorem wit61 : Wit 61 cW61 12 := wit_of (by decide +kernel) smW61 okW61 srW61 rfl (ltB rfl) (all2p_spec rfl)
theorem wit67 : Wit 67 cW67 12 := wit_of (by decide +kernel) smW67 okW67 srW67 rfl (ltB rfl) (all2p_spec rfl)
theorem wit71 : Wit 71 cW71 12 := wit_of (by decide +kernel) smW71 okW71 srW71 rfl (ltB rfl) (all2p_spec rfl)
theorem wit73 : Wit 73 cW73 12 := wit_of (by decide +kernel) smW73 okW73 srW73 rfl (ltB rfl) (all2p_spec rfl)
theorem wit79 : Wit 79 cW79 12 := wit_of (by decide +kernel) smW79 okW79 srW79 rfl (ltB rfl) (all2p_spec rfl)
theorem wit83 : Wit 83 cW83 12 := wit_of (by decide +kernel) smW83 okW83 srW83 rfl (ltB rfl) (all2p_spec rfl)
theorem wit89 : Wit 89 cW89 12 := wit_of (by decide +kernel) smW89 okW89 srW89 rfl (ltB rfl) (all2p_spec rfl)
theorem wit97 : Wit 97 cW97 12 := wit_of (by decide +kernel) smW97 okW97 srW97 rfl (ltB rfl) (all2p_spec rfl)

theorem cW7_eq : cW7 = cP11 := rfl

def wits : List (Nat × Cfg) :=
  [(7, cW7), (11, cW11), (13, cW13), (17, cW17), (19, cW19), (23, cW23), (29, cW29), (31, cW31), (37, cW37), (41, cW41), (43, cW43), (47, cW47), (53, cW53), (59, cW59), (61, cW61), (67, cW67), (71, cW71), (73, cW73), (79, cW79), (83, cW83), (89, cW89), (97, cW97)]

def n22 (p : Nat) : Nat := match Nat.ble p 23 with
  | true => 11
  | false => 12

def fsts : List (Nat × Cfg) → List Nat
  | [] => []
  | x :: l => x.1 :: fsts l

theorem wits_primes : fsts wits = [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97] := rfl

def AllL (Q : Nat → Cfg → Prop) : List (Nat × Cfg) → Prop
  | [] => True
  | x :: l => Q x.1 x.2 ∧ AllL Q l

theorem AllL.get {Q : Nat → Cfg → Prop} : ∀ {l : List (Nat × Cfg)}, AllL Q l → ∀ x, x ∈ l → Q x.1 x.2
  | [], _, _, hx => nomatch hx
  | y :: l, h, x, hx => by
    cases hx with
    | head => exact h.1
    | tail _ hx' => exact AllL.get h.2 x hx'

theorem AllL.look {Q : Nat → Cfg → Prop} : ∀ {l : List (Nat × Cfg)}, AllL Q l → ∀ p, memN p (fsts l) = true → ∃ C, Q p C
  | [], _, _, h => absurd h (fun e => Bool.noConfusion e)
  | y :: l, h, p, hp => by
    cases memN_cons hp with
    | inl e => rw [e]; exact ⟨y.2, h.1⟩
    | inr h2 => exact AllL.look h.2 p h2

theorem axis1_AllL : AllL (fun p C => Wit p C (n22 p)) wits :=
  ⟨wit7, wit11, wit13, wit17, wit19, wit23, wit29, wit31, wit37, wit41, wit43, wit47, wit53, wit59, wit61, wit67, wit71, wit73, wit79, wit83, wit89, wit97, trivial⟩

theorem axis1_all : ∀ x, x ∈ wits → Wit x.1 x.2 (n22 x.1) := axis1_AllL.get

def cmpB (q : Nat) : Bool :=
  (Nat.beq (q % 2) 0 && !Nat.beq 2 q) || ((Nat.beq (q % 3) 0 && !Nat.beq 3 q) ||
    ((Nat.beq (q % 5) 0 && !Nat.beq 5 q) || (Nat.beq (q % 7) 0 && !Nat.beq 7 q)))

theorem not_prime_of {q d : Nat} (hd : 1 < d) (h : (Nat.beq (q % d) 0 && !Nat.beq d q) = true) : ¬ IsPrime q := by
  intro hq
  have h1 := andT h
  obtain ⟨t, ht⟩ := mod_spec q d
  rw [Nat.eq_of_beq_eq_true h1.1, Nat.add_zero] at ht
  cases hq.2 d ⟨t, ht⟩ with
  | inl e => rw [e] at hd; exact Nat.lt_irrefl 1 hd
  | inr e => exact Nat.ne_of_beq_eq_false (notT h1.2) e

theorem cmpB_spec {q : Nat} (h : cmpB q = true) : ¬ IsPrime q := by
  cases orT h with
  | inl h => exact not_prime_of (ltB rfl) h
  | inr h =>
    cases orT h with
    | inl h => exact not_prime_of (ltB rfl) h
    | inr h =>
      cases orT h with
      | inl h => exact not_prime_of (ltB rfl) h
      | inr h => exact not_prime_of (ltB rfl) h

theorem list_full : allN (fun q => Nat.ble q 6 || (memN q (fsts wits) || cmpB q)) 100 = true := by decide +kernel

theorem axis1 {p : Nat} (hp : IsPrime p) (h7 : 7 ≤ p) (h100 : p < 100) : ∃ C, Wit p C (n22 p) := by
  cases orT (allN_spec list_full p h100) with
  | inl h => exact absurd (Nat.le_of_ble_eq_true h) (Nat.not_le_of_lt h7)
  | inr h =>
    cases orT h with
    | inl h => exact axis1_AllL.look p h
    | inr h => exact absurd hp (cmpB_spec h)

end Radix
