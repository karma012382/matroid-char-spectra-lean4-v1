import SignP.Small
set_option genInjectivity false
set_option genCtorIdx false
namespace SignP
open LiftP DesignKit

section
variable {n : Nat} {χ : Fin n → Fin n → Fin n → Int}

def GQ (χ : Fin n → Fin n → Fin n → Int) (x a b c d : Fin n) : Prop :=
  GPSign (χ x a b * χ x c d) (-(χ x a c * χ x b d)) (χ x a d * χ x b c)

theorem dneg (t : Int) : - -t = t := ring1 t (fun t => .neg (.neg t)) (fun t => t) rfl

variable (h23 : ∀ x y z, χ x z y = -(χ x y z))
include h23

theorem GQ.bc {x a b c d : Fin n} (h : GQ χ x a b c d) : GQ χ x a c b d := by
  have h1 := h.swap12.neg
  unfold GQ
  rw [h23 x b c]
  rw [dneg] at h1
  have e : χ x a d * -(χ x b c) = -(χ x a d * χ x b c) := zmul_neg _ _
  rw [e]; exact h1
theorem GQ.ab {x a b c d : Fin n} (h : GQ χ x a b c d) : GQ χ x b a c d := by
  have h1 := h.swap23.neg
  unfold GQ
  rw [h23 x a b]
  rw [dneg] at h1
  rw [zneg_mul, zmul_comm (χ x b c), zmul_comm (χ x b d)]; exact h1
theorem GQ.cd {x a b c d : Fin n} (h : GQ χ x a b c d) : GQ χ x a b d c := by
  have h1 := h.swap23.neg
  unfold GQ
  rw [h23 x c d]
  rw [dneg] at h1
  rw [zmul_neg]; exact h1

variable (hv : ∀ x y z, χ x y z = -1 ∨ χ x y z = 0 ∨ χ x y z = 1)
include hv

theorem alt_same (x a : Fin n) : χ x a a = 0 := by
  have h := h23 x a a
  cases hv x a a with
  | inl e => rw [e] at h; exact absurd h (by decide)
  | inr h' => cases h' with
    | inl e => exact e
    | inr e => rw [e] at h; exact absurd h (by decide)

theorem GQ.eq (x a c d : Fin n) : GQ χ x a a c d := by
  unfold GQ
  rw [alt_same h23 hv, zzero_mul, zmul_comm (χ x a d)]
  have pm : ∀ s t : Int, (s = -1 ∨ s = 0 ∨ s = 1) → (t = -1 ∨ t = 0 ∨ t = 1) → GPSign 0 (-(s * t)) (s * t) := by
    intro s t hs ht
    rcases hs with hs | hs | hs <;> rcases ht with ht | ht | ht <;> rw [hs, ht]
    · exact Or.inr ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact Or.inr ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact Or.inr ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact Or.inr ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
  exact pm _ _ (hv _ _ _) (hv _ _ _)

omit h23 hv in
theorem tri_f (a b : Fin n) : a.val < b.val ∨ a = b ∨ b.val < a.val := by
  cases Nat.lt_or_ge a.val b.val with
  | inl h => exact Or.inl h
  | inr h => cases Nat.eq_or_lt_of_le h with
    | inl e => exact Or.inr (Or.inl (Fin.eq_of_val_eq e.symm))
    | inr h => exact Or.inr (Or.inr h)

theorem gp_all (hs : ∀ x a b c d, a.val < b.val → b.val < c.val → c.val < d.val → GQ χ x a b c d) (x a b c d : Fin n) :
    GQ χ x a b c d := by
  have Eab : ∀ a c d, GQ χ x a a c d := fun a c d => GQ.eq h23 hv x a c d
  have Ebc : ∀ a b d, GQ χ x a b b d := fun a b d => ((Eab b a d).bc h23).ab h23
  have Ecd : ∀ a b c, GQ χ x a b c c := fun a b c => ((Ebc a c b).cd h23).bc h23

  have s1 : ∀ a b c d, b.val < c.val → c.val < d.val → GQ χ x a b c d := by
    intro a b c d hbc hcd
    rcases tri_f a b with h | h | h
    · exact hs x a b c d h hbc hcd
    · rw [h]; exact Eab _ _ _
    · refine GQ.ab h23 ?_
      rcases tri_f a c with h' | h' | h'
      · exact hs x b a c d h h' hcd
      · rw [h']; exact Ebc _ _ _
      · refine GQ.bc h23 ?_
        rcases tri_f a d with h'' | h'' | h''
        · exact hs x b c a d hbc h' h''
        · rw [h'']; exact Ecd _ _ _
        · exact GQ.cd h23 (hs x b c d a hbc hcd h'')
  have s2 : ∀ a b c d, c.val < d.val → GQ χ x a b c d := by
    intro a b c d hcd
    rcases tri_f b c with h | h | h
    · exact s1 a b c d h hcd
    · rw [h]; exact Ebc _ _ _
    · refine GQ.bc h23 ?_
      rcases tri_f b d with h' | h' | h'
      · exact s1 a c b d h h'
      · rw [h']; exact Ecd _ _ _
      · exact GQ.cd h23 (s1 a c d b hcd h')
  rcases tri_f c d with h | h | h
  · exact s2 a b c d h
  · rw [h]; exact Ecd _ _ _
  · exact GQ.cd h23 (s2 a b d c h)

end

def cz : Nat → Int
  | 0 => 0
  | 1 => 1
  | _+2 => -1

def chC (n T x y z : Nat) : Nat := Nat.mod (Nat.shiftRight T (2 * (n * (n * x + y) + z))) 4
def chT (n T : Nat) (x y z : Nat) : Int := cz (chC n T x y z)

theorem cz_vals : ∀ k, cz k = -1 ∨ cz k = 0 ∨ cz k = 1
  | 0 => Or.inr (Or.inl rfl)
  | 1 => Or.inr (Or.inr rfl)
  | _+2 => Or.inl rfl

def zeq : Int → Int → Bool
  | .ofNat a, .ofNat b => Nat.beq a b
  | .negSucc a, .negSucc b => Nat.beq a b
  | .ofNat _, .negSucc _ => false
  | .negSucc _, .ofNat _ => false
theorem zeq_eq : ∀ {a b : Int}, zeq a b = true → a = b
  | .ofNat _, .ofNat _, h => congrArg Int.ofNat (Nat.eq_of_beq_eq_true h)
  | .negSucc _, .negSucc _, h => congrArg Int.negSucc (Nat.eq_of_beq_eq_true h)
  | .ofNat _, .negSucc _, h => Bool.noConfusion h
  | .negSucc _, .ofNat _, h => Bool.noConfusion h

def altB (C : Cfg) (T : Nat) : Bool :=
  allN (fun x => allN (fun y => allN (fun z =>
    zeq (chT C.n T y x z) (-(chT C.n T x y z)) && (zeq (chT C.n T x z y) (-(chT C.n T x y z)) &&
      (bif nonT C x y z then !zI (chT C.n T x y z) else zI (chT C.n T x y z)))) C.n) C.n) C.n

def gpS (a b c : Int) : Bool :=
  (zI a && (zI b && zI c)) || ((zeq a 1 || (zeq b 1 || zeq c 1)) && (zeq a (-1) || (zeq b (-1) || zeq c (-1))))
theorem gpS_sound {a b c : Int} (h : gpS a b c = true) : GPSign a b c := by
  cases orT h with
  | inl h => exact Or.inl ⟨zI_eq (andT h).1, zI_eq (andT (andT h).2).1, zI_eq (andT (andT h).2).2⟩
  | inr h =>
    have h1 := andT h
    have f : ∀ {v : Int}, (zeq a v || (zeq b v || zeq c v)) = true → a = v ∨ b = v ∨ c = v := fun h => by
      cases orT h with
      | inl h => exact Or.inl (zeq_eq h)
      | inr h => cases orT h with
        | inl h => exact Or.inr (Or.inl (zeq_eq h))
        | inr h => exact Or.inr (Or.inr (zeq_eq h))
    exact Or.inr ⟨f h1.1, f h1.2⟩

def gpB (n T : Nat) : Bool :=
  allN (fun x => allTri n (fun a b c => allN (fun d => Nat.ble d c ||
    gpS (chT n T x a b * chT n T x c d) (-(chT n T x a c * chT n T x b d)) (chT n T x a d * chT n T x b c)) n)) n

theorem chiB_sound {C : Cfg} {T : Nat} (h1 : altB C T = true) (h2 : gpB C.n T = true) (M : Mat3 C.n)
    (hM : ∀ x y z, M.B x y z ↔ cfgB C x y z) : IsChirotope M (fun x y z => chT C.n T x.val y.val z.val) := by
  have a : ∀ x y z : Fin C.n, _ := fun x y z => andT (allN_spec (allN_spec (allN_spec h1 x.val x.isLt) y.val y.isLt) z.val z.isLt)
  have v : ∀ x y z : Fin C.n, chT C.n T x.val y.val z.val = -1 ∨ chT C.n T x.val y.val z.val = 0 ∨ chT C.n T x.val y.val z.val = 1 :=
    fun x y z => cz_vals _
  have a23 : ∀ x y z : Fin C.n, chT C.n T x.val z.val y.val = -(chT C.n T x.val y.val z.val) := fun x y z => zeq_eq (andT (a x y z).2).1
  refine ⟨v, fun x y z => zeq_eq (a x y z).1, a23, fun x y z => ?_, ?_⟩
  · have h3 := (andT (a x y z).2).2
    refine Iff.trans (hM x y z) (Iff.trans nonT_iff.symm ?_)
    show nonT C x.val y.val z.val = true ↔ chT C.n T x.val y.val z.val ≠ 0
    cases hn : nonT C x.val y.val z.val with
    | true =>
      rw [hn] at h3
      exact ⟨fun _ e => by rw [e] at h3; exact Bool.noConfusion h3, fun _ => rfl⟩
    | false =>
      rw [hn] at h3
      exact ⟨fun h => Bool.noConfusion h, fun h => absurd (zI_eq h3) h⟩
  · refine gp_all (χ := fun x y z : Fin C.n => chT C.n T x.val y.val z.val) a23 v (fun x a b c d hab hbc hcd => ?_)
    have h4 := allN_spec (allTri_spec (allN_spec h2 x.val x.isLt) a.val b.val c.val hab hbc c.isLt) d.val d.isLt
    cases orT h4 with
    | inl h => exact absurd (Nat.le_of_ble_eq_true h) (Nat.not_le_of_lt hcd)
    | inr h => exact gpS_sound h

end SignP
