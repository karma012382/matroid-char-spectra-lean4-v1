import Spectrum.Defs
set_option genInjectivity false
set_option genCtorIdx false
namespace Spectrum
open SignP LiftP DesignKit

section
variable {K : Type} (F : DField K)

theorem ofInt_mulz {c : Nat} (h : F.ofInt c = F.zero) (z : Int) : F.ofInt (c * z) = F.zero := by
  rw [F.ofInt_mul, h, F.toCR.zero_mul]
theorem HasChar.self {c : Nat} (h : HasChar F c) : F.ofInt c = F.zero :=
  (h c).2 ⟨1, ring2 (c : Int) 0 (fun a _ => a) (fun a _ => a * 1) rfl⟩

theorem hasChar_of {p : Nat} (hp : IsPrime p) (h : F.ofInt p = F.zero) : HasChar F p := by
  intro m
  constructor
  · intro hm
    cases hd : dvdB p m with
    | true =>
      obtain ⟨z, hz⟩ := dvdB_true (ppos hp) hd
      exact ⟨z, by rw [← hz, zsub0]⟩
    | false =>
      obtain ⟨b, z, hb⟩ := resP_inv hp m (dvdB_false (ppos hp) hd)
      rw [zsub0] at hb
      have e : F.ofInt (m * b - 1) = F.zero := by rw [hb]; exact ofInt_mulz F h z
      rw [Int.sub_eq_add_neg, F.ofInt_add, F.ofInt_mul, hm, F.toCR.zero_mul, F.toCR.zero_add, F.ofInt_neg, F.ofInt_one] at e
      exact absurd e (neg_ne F F.one_ne)
  · intro ⟨z, hz⟩
    rw [hz]; exact ofInt_mulz F h z

theorem dvd_of_z {c a : Nat} (h : ∃ z : Int, (a : Int) = c * z) : c ∣ a := by
  obtain ⟨z, hz⟩ := h
  exact dvd_of_cg ⟨z, by rw [zsub0]; exact hz⟩
theorem z_of_dvd {c a : Nat} (h : c ∣ a) : ∃ z : Int, (a : Int) = c * z := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by rw [hk]; rfl⟩

theorem hasChar_prime {c : Nat} (h : HasChar F c) (h0 : c ≠ 0) : IsPrime c := by
  have pos : 0 < c := Nat.lt_of_le_of_ne (Nat.zero_le c) (Ne.symm h0)
  have n1 : c ≠ 1 := fun e => by
    have h1 := h.self
    rw [e] at h1
    exact F.one_ne (F.ofInt_one.symm.trans h1)
  refine ⟨Nat.lt_of_le_of_ne pos (Ne.symm n1), fun d hd => ?_⟩
  obtain ⟨e, he⟩ := hd
  have h1 := h.self
  have h2 : F.mul (F.ofInt (d : Int)) (F.ofInt (e : Int)) = F.zero := by
    rw [← F.ofInt_mul]
    have : ((d : Int) * (e : Int)) = ((c : Nat) : Int) := by rw [he]; rfl
    rw [this]; exact h1
  cases F.mul_eq_zero h2 with
  | inl hd0 =>
    refine Or.inr (Nat.le_antisymm (le_of_dvd' pos ⟨e, he⟩) (le_of_dvd' ?_ (dvd_of_z ((h d).1 hd0))))
    cases Nat.eq_zero_or_pos d with
    | inr h' => exact h'
    | inl h' => rw [h', Nat.zero_mul] at he; exact absurd he h0
  | inr he0 =>
    refine Or.inl ?_
    have hce := dvd_of_z ((h e).1 he0)
    have epos : 0 < e := by
      cases Nat.eq_zero_or_pos e with
      | inr h' => exact h'
      | inl h' => rw [h', Nat.mul_zero] at he; exact absurd he h0
    have hle := le_of_dvd' epos hce
    cases d with
    | zero => rw [Nat.zero_mul] at he; exact absurd he h0
    | succ d => cases d with
      | zero => rfl
      | succ d =>
        refine absurd hle (Nat.not_le_of_lt ?_)
        rw [he, Nat.succ_mul]
        exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left (Nat.mul_pos (Nat.succ_pos d) epos)) (Nat.le_refl _)

theorem hasChar_iff {p : Nat} (hp : IsPrime p) : HasChar F p ↔ F.ofInt p = F.zero := ⟨HasChar.self F, hasChar_of F hp⟩

theorem hasChar_uniq {c d : Nat} (h : HasChar F c) (h' : HasChar F d) : c = d := by
  have h1 : c ∣ d := dvd_of_z ((h d).1 (HasChar.self F h'))
  have h2 : d ∣ c := dvd_of_z ((h' c).1 (HasChar.self F h))
  cases Nat.eq_zero_or_pos c with
  | inl e => obtain ⟨k, hk⟩ := h1; rw [e, Nat.zero_mul] at hk; rw [e, hk]
  | inr hc => cases Nat.eq_zero_or_pos d with
    | inl e => obtain ⟨k, hk⟩ := h2; rw [e, Nat.zero_mul] at hk; rw [e, hk]
    | inr hd => exact Nat.le_antisymm (le_of_dvd' hd h1) (le_of_dvd' hc h2)

theorem char0_atLeast (h : HasChar F 0) (m : Nat) : AtLeast K m := by
  refine ⟨fun i => F.ofInt (i : Int), fun i j _ _ e => ?_⟩
  have e : F.ofInt (i : Int) = F.ofInt (j : Int) := e
  have e1 : F.ofInt ((i : Int) - (j : Int)) = F.zero := by
    rw [Int.sub_eq_add_neg, F.ofInt_add, F.ofInt_neg, e]; exact F.toCR.add_neg _
  obtain ⟨z, hz⟩ := (h _).1 e1
  have hz0 : ((0 : Nat) : Int) * z = 0 := zzero_mul z
  have e2 : (i : Int) - (j : Int) = 0 := hz.trans hz0
  have e3 : (i : Int) = (j : Int) := by
    have e4 : (i : Int) - (j : Int) + (j : Int) = (i : Int) :=
      ring2 (i : Int) (j : Int) (fun a b => a - b + b) (fun a _ => a) rfl
    rw [e2, zzero_add] at e4; exact e4.symm
  exact Int.ofNat.inj e3

end

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  have e : (Zp p hp).ofInt ((a * b : Nat) : Int) = (Zp p hp).zero := by
    obtain ⟨z, hz⟩ := z_of_dvd h
    rw [hz]; exact ofInt_mulz _ (Zp_char hp) z
  have e1 : (Zp p hp).mul ((Zp p hp).ofInt (a : Int)) ((Zp p hp).ofInt (b : Int)) = (Zp p hp).zero :=
    ((Zp p hp).ofInt_mul (a : Int) (b : Int)).symm.trans e
  exact ((Zp p hp).mul_eq_zero e1).elim (fun h => Or.inl (dvd_of_cg ((Zp_ofInt hp _).1 h)))
    (fun h => Or.inr (dvd_of_cg ((Zp_ofInt hp _).1 h)))

theorem prime_dvd_prime {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (h : p ∣ q) : p = q := by
  cases hq.2 p h with
  | inl e => rw [e] at hp; exact absurd hp.1 (by decide)
  | inr e => exact e

theorem dvd_prodL {c : Nat} (hc : IsPrime c) : ∀ {P : List Nat}, (∀ p, p ∈ P → IsPrime p) → (c ∣ prodL P ↔ c ∈ P)
  | [], _ => ⟨fun h => absurd (le_of_dvd' (Nat.succ_pos 0) h) (Nat.not_le_of_lt hc.1), fun h => nomatch h⟩
  | p :: l, hP => by
    have ih := dvd_prodL hc (P := l) (fun q hq => hP q (List.Mem.tail _ hq))
    constructor
    · intro h
      cases prime_dvd_mul hc h with
      | inl h => rw [prime_dvd_prime hc (hP p (List.Mem.head _)) h]; exact List.Mem.head _
      | inr h => exact List.Mem.tail _ (ih.1 h)
    · intro h
      cases h with
      | head => exact ⟨prodL l, rfl⟩
      | tail _ h =>
        obtain ⟨k, hk⟩ := ih.2 h
        refine ⟨p * k, ?_⟩
        show p * prodL l = _
        rw [hk, mul_as', Nat.mul_comm p c, ← mul_as']
where
  mul_as' {a b : Nat} : ∀ {c : Nat}, a * (b * c) = a * b * c
    | 0 => rfl
    | c+1 => by
      show a * (b * c + b) = a * b * c + a * b
      rw [Nat.mul_add, mul_as']

theorem prodL_pos : ∀ {P : List Nat}, (∀ p, p ∈ P → IsPrime p) → 0 < prodL P
  | [], _ => Nat.succ_pos 0
  | p :: _, h => Nat.mul_pos (ppos (h p (List.Mem.head _))) (prodL_pos (fun q hq => h q (List.Mem.tail _ hq)))

end Spectrum
