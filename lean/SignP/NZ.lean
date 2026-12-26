import SignP.Forms
set_option genInjectivity false
set_option genCtorIdx false
namespace SignP
open LiftP DesignKit

section
variable {R : Type} {S : CR R}

theorem neg_nz {a : R} (h : a ≠ S.zero) : S.neg a ≠ S.zero := fun e => h (by
  have h2 := congrArg S.neg e
  rw [S.neg_neg, S.neg_zero] at h2; exact h2)

theorem pm (h1 : S.one ≠ S.zero) {z : Int} (h : z = 1 ∨ z = -1) : S.ofInt z ≠ S.zero := by
  cases h with
  | inl h => rw [h, S.ofInt_one]; exact h1
  | inr h =>
    rw [h]
    show S.ofInt (-(1:Int)) ≠ S.zero
    rw [S.ofInt_neg, S.ofInt_one]; exact neg_nz h1
theorem pm2 (h2 : S.ofInt 2 ≠ S.zero) {z : Int} (h : z = 2 ∨ z = -2) : S.ofInt z ≠ S.zero := by
  cases h with
  | inl h => rw [h]; exact h2
  | inr h =>
    rw [h]
    show S.ofInt (-(2:Int)) ≠ S.zero
    rw [S.ofInt_neg]; exact neg_nz h2

theorem lt_T {K G y : Nat} (h : y < K) : 2 * y + 1 < 2 * (K + G) + 3 :=
  Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.le_of_lt h) (Nat.le_add_right K G)))))
    (Nat.le_succ _)
theorem lt_R {K G g : Nat} (h : g < G) : 2 * g + 2 < 2 * (K + G) + 3 :=
  Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.le_of_lt h) (Nat.le_add_left G K)))))

variable {P : Prog} {v : Nat → R}

theorem triD {a b c : Lab} (h : S.ofInt ((tfL S P v c).d - (tfL S P v b).d - (tfL S P v a).d) ≠ S.zero) :
    NZ S (nT P) (tri S P v a b c) := Or.inl ⟨0, Nat.succ_pos _, h⟩
theorem triT {a b c : Lab} {y : Nat} (hy : y < P.K)
    (h : S.ofInt ((tfL S P v c).t y - (tfL S P v b).t y - (tfL S P v a).t y) ≠ S.zero) :
    NZ S (nT P) (tri S P v a b c) :=
  Or.inl ⟨2*y+1, lt_T hy, by rw [tri_co, (tagR y).2]; exact h⟩
theorem triR {a b c : Lab} {g : Nat} (hg : g < P.G)
    (h : S.ofInt ((tfL S P v c).r g - (tfL S P v b).r g - (tfL S P v a).r g) ≠ S.zero) :
    NZ S (nT P) (tri S P v a b c) :=
  Or.inl ⟨2*g+2, lt_R hg, by rw [tri_co, (tagR g).1]; exact h⟩

def X4 (r r' : Nat) (i j k o m : Bool) : Int := t4C r' i j k o - t4B r i j k o - b2 m
def X2 (r : Nat) (i k m : Bool) : Int := b2 i - t2B r i k - b2 m

theorem uK (S : CR R) (a : R) : S.op.sub a S.zero = a := by show S.add a (S.neg S.zero) = a; rw [S.neg_zero, S.add_zero]
theorem k2 (S : CR R) (a b : R) : S.op.sub (S.op.sub S.zero (S.op.sub a (S.add a b))) S.zero = b := by
  rw [← S.ofInt_zero]
  exact ringR S (envR S.zero [a, b]) (eop.sub (eop.sub (.c 0) (eop.sub (.v 0) (.add (.v 0) (.v 1)))) (.c 0)) (.v 1) (by decide +kernel)

theorem nz_in (h1 : S.one ≠ S.zero) (hK : 0 < P.K) (v0 : v 0 = S.zero) {g : Nat} (hi : (P.cy g).idx P.K) (hv : (P.cy g).val S v)
    (hn : (P.cy g).gen S v) {r r' m : Nat} {s : Bool} (hm : m < P.K) (hr : r < (P.cy g).sz) (hr' : r' < (P.cy g).sz)
    (h : incC (P.cy g) r r' m s = false) : NZ S (nT P) (tri S P v (.A m s) (.B g r) (.C g r')) := by
  have gD : (dC (P.cy g) r' - 0 - b2 s = 1 ∨ dC (P.cy g) r' - 0 - b2 s = -1) → NZ S (nT P) (tri S P v (.A m s) (.B g r) (.C g r')) :=
    fun h => triD (pm h1 h)
  have gT : ∀ y, y < P.K → S.ofInt (tC (P.cy g) r' y - tB (P.cy g) r y - b2 (Nat.beq m y)) ≠ S.zero →
      NZ S (nT P) (tri S P v (.A m s) (.B g r) (.C g r')) := fun y hy h => triT hy h
  have gC : S.op.sub (S.op.sub (cC S v (P.cy g) r') (cB S v (P.cy g) r)) (bif s then v m else S.zero) ≠ S.zero →
      NZ S (nT P) (tri S P v (.A m s) (.B g r) (.C g r')) := Or.inr
  generalize NZ S (nT P) (tri S P v (.A m s) (.B g r) (.C g r')) = Goal at gD gT gC ⊢
  have rf : ∀ a, Nat.beq a a = true := beq_refl'
  have an : ∀ {a : Nat}, (Nat.beq a a && true) = false → False := fun {a} h => by rw [beq_refl'] at h; exact Bool.noConfusion h
  generalize P.cy g = c at *
  cases c with
  | four i j k =>
    obtain ⟨⟨iK, jK, kK⟩, ⟨ik, jk⟩, i0, j0, k0⟩ := hi
    have hk : v k = S.add (v i) (v j) := Eq.symm hv
    have gT4 : ∀ y, y < P.K → ∀ x1 x2 x3 x4 x5 : Bool, Nat.beq i y = x1 → Nat.beq j y = x2 → Nat.beq k y = x3 →
        Nat.beq 0 y = x4 → Nat.beq m y = x5 → (X4 r r' x1 x2 x3 x4 x5 = 1 ∨ X4 r r' x1 x2 x3 x4 x5 = -1) → Goal := by
      intro y hy x1 x2 x3 x4 x5 e1 e2 e3 e4 e5 hx
      rw [← e1, ← e2, ← e3, ← e4, ← e5] at hx
      exact gT y hy (pm h1 hx)
    cases Nat.decEq i j with
    | isTrue e =>
      have hn := hn e
      subst e
      have g2 : (X4 r r' (Nat.beq i i) (Nat.beq i i) (Nat.beq k i) (Nat.beq 0 i) (Nat.beq m i) = 2 ∨
          X4 r r' (Nat.beq i i) (Nat.beq i i) (Nat.beq k i) (Nat.beq 0 i) (Nat.beq m i) = -2) → Goal :=
        fun h => gT i iK (pm2 hn.1 h)
      cases Nat.decEq m i with
      | isTrue em =>
        have em' := em.symm
        subst em'
        have gi := gT4 i iK true true false false true (rf _) (rf _) (nbeqF (Ne.symm ik)) (nbeqF (Ne.symm i0)) (rf _)
        have gk := gT4 k kK false false true false false (nbeqF ik) (nbeqF ik) (rf _) (nbeqF (Ne.symm k0)) (nbeqF ik)
        have g0 := gT4 0 hK false false false true false (nbeqF i0) (nbeqF i0) (nbeqF k0) (rf _) (nbeqF i0)
        rcases lt4 hr with e | e | e | e <;> rcases lt4 hr' with e' | e' | e' | e' <;> subst e <;> subst e' <;> cases s <;>
          first
          | exact gD (Or.inl rfl)
          | exact gD (Or.inr rfl)
          | exact gi (Or.inl rfl)
          | exact gi (Or.inr rfl)
          | exact gk (Or.inl rfl)
          | exact gk (Or.inr rfl)
          | exact g0 (Or.inl rfl)
          | exact g0 (Or.inr rfl)
          | exact (an h).elim
          | exact Bool.noConfusion h
      | isFalse mi =>
        cases Nat.decEq m k with
        | isTrue em =>
          have em' := em.symm
          subst em'
          have gi := gT4 i iK true true false false false (rf _) (rf _) (nbeqF (Ne.symm ik)) (nbeqF (Ne.symm i0)) (nbeqF (Ne.symm ik))
          have gk := gT4 k kK false false true false true (nbeqF ik) (nbeqF ik) (rf _) (nbeqF (Ne.symm k0)) (rf _)
          have g0 := gT4 0 hK false false false true false (nbeqF i0) (nbeqF i0) (nbeqF k0) (rf _) (nbeqF k0)
          rcases lt4 hr with e | e | e | e <;> rcases lt4 hr' with e' | e' | e' | e' <;> subst e <;> subst e' <;> cases s <;>
            first
            | exact gD (Or.inl rfl)
            | exact gD (Or.inr rfl)
            | exact gi (Or.inl rfl)
            | exact gi (Or.inr rfl)
            | exact gk (Or.inl rfl)
            | exact gk (Or.inr rfl)
            | exact g0 (Or.inl rfl)
            | exact g0 (Or.inr rfl)
            | exact gC (by show S.op.sub (S.op.sub S.zero (S.op.sub (v i) (v k))) S.zero ≠ S.zero; rw [hk, k2 S]; exact hn.2)
            | exact g2 (by rw [rf, nbeqF (Ne.symm ik), nbeqF (Ne.symm i0)]; exact Or.inl rfl)
            | exact (an h).elim
            | exact Bool.noConfusion h
        | isFalse mk =>
          cases Nat.decEq m 0 with
          | isTrue em =>
            have em' := em.symm
            subst em'
            have gi := gT4 i iK true true false false false (rf _) (rf _) (nbeqF (Ne.symm ik)) (nbeqF (Ne.symm i0)) (nbeqF (Ne.symm i0))
            have gk := gT4 k kK false false true false false (nbeqF ik) (nbeqF ik) (rf _) (nbeqF (Ne.symm k0)) (nbeqF (Ne.symm k0))
            have g0 := gT4 0 hK false false false true true (nbeqF i0) (nbeqF i0) (nbeqF k0) (rf _) (rf _)
            rcases lt4 hr with e | e | e | e <;> rcases lt4 hr' with e' | e' | e' | e' <;> subst e <;> subst e' <;> cases s <;>
              first
              | exact gD (Or.inl rfl)
              | exact gD (Or.inr rfl)
              | exact gi (Or.inl rfl)
              | exact gi (Or.inr rfl)
              | exact gk (Or.inl rfl)
              | exact gk (Or.inr rfl)
              | exact g0 (Or.inl rfl)
              | exact g0 (Or.inr rfl)
              | exact gC (by show S.op.sub (S.op.sub (v i) S.zero) (v 0) ≠ S.zero; rw [v0, uK S, uK S]; exact hn.2)
              | exact g2 (by rw [rf, nbeqF (Ne.symm ik), nbeqF (Ne.symm i0)]; exact Or.inl rfl)
              | exact (an h).elim
              | exact Bool.noConfusion h
          | isFalse m0 =>
            have gi := gT4 i iK true true false false false (rf _) (rf _) (nbeqF (Ne.symm ik)) (nbeqF (Ne.symm i0)) (nbeqF mi)
            have gk := gT4 k kK false false true false false (nbeqF ik) (nbeqF ik) (rf _) (nbeqF (Ne.symm k0)) (nbeqF mk)
            have g0 := gT4 0 hK false false false true false (nbeqF i0) (nbeqF i0) (nbeqF k0) (rf _) (nbeqF m0)
            rcases lt4 hr with e | e | e | e <;> rcases lt4 hr' with e' | e' | e' | e' <;> subst e <;> subst e' <;> cases s <;>
              first
              | exact gD (Or.inl rfl)
              | exact gD (Or.inr rfl)
              | exact gi (Or.inl rfl)
              | exact gi (Or.inr rfl)
              | exact gk (Or.inl rfl)
              | exact gk (Or.inr rfl)
              | exact g0 (Or.inl rfl)
              | exact g0 (Or.inr rfl)
              | exact (an h).elim
              | exact Bool.noConfusion h
    | isFalse ij =>
      cases Nat.decEq m i with
      | isTrue em =>
        have em' := em.symm
        subst em'
        have gi := gT4 i iK true false false false true (rf _) (nbeqF (Ne.symm ij)) (nbeqF (Ne.symm ik)) (nbeqF (Ne.symm i0)) (rf _)
        have gj := gT4 j jK false true false false false (nbeqF ij) (rf _) (nbeqF (Ne.symm jk)) (nbeqF (Ne.symm j0)) (nbeqF ij)
        have gk := gT4 k kK false false true false false (nbeqF ik) (nbeqF jk) (rf _) (nbeqF (Ne.symm k0)) (nbeqF ik)
        have g0 := gT4 0 hK false false false true false (nbeqF i0) (nbeqF j0) (nbeqF k0) (rf _) (nbeqF i0)
        rcases lt4 hr with e | e | e | e <;> rcases lt4 hr' with e' | e' | e' | e' <;> subst e <;> subst e' <;> cases s <;>
          first
          | exact gD (Or.inl rfl)
          | exact gD (Or.inr rfl)
          | exact gi (Or.inl rfl)
          | exact gi (Or.inr rfl)
          | exact gk (Or.inl rfl)
          | exact gk (Or.inr rfl)
          | exact g0 (Or.inl rfl)
          | exact g0 (Or.inr rfl)
          | exact gj (Or.inl rfl)
          | exact gj (Or.inr rfl)
          | exact (an h).elim
          | exact Bool.noConfusion h
      | isFalse mi =>
        cases Nat.decEq m j with
        | isTrue em =>
          have em' := em.symm
          subst em'
          have gi := gT4 i iK true false false false false (rf _) (nbeqF (Ne.symm ij)) (nbeqF (Ne.symm ik)) (nbeqF (Ne.symm i0)) (nbeqF (Ne.symm ij))
          have gj := gT4 j jK false true false false true (nbeqF ij) (rf _) (nbeqF (Ne.symm jk)) (nbeqF (Ne.symm j0)) (rf _)
          have gk := gT4 k kK false false true false false (nbeqF ik) (nbeqF jk) (rf _) (nbeqF (Ne.symm k0)) (nbeqF jk)
          have g0 := gT4 0 hK false false false true false (nbeqF i0) (nbeqF j0) (nbeqF k0) (rf _) (nbeqF j0)
          rcases lt4 hr with e | e | e | e <;> rcases lt4 hr' with e' | e' | e' | e' <;> subst e <;> subst e' <;> cases s <;>
            first
            | exact gD (Or.inl rfl)
            | exact gD (Or.inr rfl)
            | exact gi (Or.inl rfl)
            | exact gi (Or.inr rfl)
            | exact gk (Or.inl rfl)
            | exact gk (Or.inr rfl)
            | exact g0 (Or.inl rfl)
            | exact g0 (Or.inr rfl)
            | exact gj (Or.inl rfl)
            | exact gj (Or.inr rfl)
            | exact (an h).elim
            | exact Bool.noConfusion h
        | isFalse mj =>
          cases Nat.decEq m k with
          | isTrue em =>
            have em' := em.symm
            subst em'
            have gi := gT4 i iK true false false false false (rf _) (nbeqF (Ne.symm ij)) (nbeqF (Ne.symm ik)) (nbeqF (Ne.symm i0)) (nbeqF (Ne.symm ik))
            have gj := gT4 j jK false true false false false (nbeqF ij) (rf _) (nbeqF (Ne.symm jk)) (nbeqF (Ne.symm j0)) (nbeqF (Ne.symm jk))
            have gk := gT4 k kK false false true false true (nbeqF ik) (nbeqF jk) (rf _) (nbeqF (Ne.symm k0)) (rf _)
            have g0 := gT4 0 hK false false false true false (nbeqF i0) (nbeqF j0) (nbeqF k0) (rf _) (nbeqF k0)
            rcases lt4 hr with e | e | e | e <;> rcases lt4 hr' with e' | e' | e' | e' <;> subst e <;> subst e' <;> cases s <;>
              first
              | exact gD (Or.inl rfl)
              | exact gD (Or.inr rfl)
              | exact gi (Or.inl rfl)
              | exact gi (Or.inr rfl)
              | exact gk (Or.inl rfl)
              | exact gk (Or.inr rfl)
              | exact g0 (Or.inl rfl)
              | exact g0 (Or.inr rfl)
              | exact gj (Or.inl rfl)
              | exact gj (Or.inr rfl)
              | exact (an h).elim
              | exact Bool.noConfusion h
          | isFalse mk =>
            cases Nat.decEq m 0 with
            | isTrue em =>
              have em' := em.symm
              subst em'
              have gi := gT4 i iK true false false false false (rf _) (nbeqF (Ne.symm ij)) (nbeqF (Ne.symm ik)) (nbeqF (Ne.symm i0)) (nbeqF (Ne.symm i0))
              have gj := gT4 j jK false true false false false (nbeqF ij) (rf _) (nbeqF (Ne.symm jk)) (nbeqF (Ne.symm j0)) (nbeqF (Ne.symm j0))
              have gk := gT4 k kK false false true false false (nbeqF ik) (nbeqF jk) (rf _) (nbeqF (Ne.symm k0)) (nbeqF (Ne.symm k0))
              have g0 := gT4 0 hK false false false true true (nbeqF i0) (nbeqF j0) (nbeqF k0) (rf _) (rf _)
              rcases lt4 hr with e | e | e | e <;> rcases lt4 hr' with e' | e' | e' | e' <;> subst e <;> subst e' <;> cases s <;>
                first
                | exact gD (Or.inl rfl)
                | exact gD (Or.inr rfl)
                | exact gi (Or.inl rfl)
                | exact gi (Or.inr rfl)
                | exact gk (Or.inl rfl)
                | exact gk (Or.inr rfl)
                | exact g0 (Or.inl rfl)
                | exact g0 (Or.inr rfl)
                | exact gj (Or.inl rfl)
                | exact gj (Or.inr rfl)
                | exact (an h).elim
                | exact Bool.noConfusion h
            | isFalse m0 =>
              have gi := gT4 i iK true false false false false (rf _) (nbeqF (Ne.symm ij)) (nbeqF (Ne.symm ik)) (nbeqF (Ne.symm i0)) (nbeqF mi)
              have gj := gT4 j jK false true false false false (nbeqF ij) (rf _) (nbeqF (Ne.symm jk)) (nbeqF (Ne.symm j0)) (nbeqF mj)
              have gk := gT4 k kK false false true false false (nbeqF ik) (nbeqF jk) (rf _) (nbeqF (Ne.symm k0)) (nbeqF mk)
              have g0 := gT4 0 hK false false false true false (nbeqF i0) (nbeqF j0) (nbeqF k0) (rf _) (nbeqF m0)
              rcases lt4 hr with e | e | e | e <;> rcases lt4 hr' with e' | e' | e' | e' <;> subst e <;> subst e' <;> cases s <;>
                first
                | exact gD (Or.inl rfl)
                | exact gD (Or.inr rfl)
                | exact gi (Or.inl rfl)
                | exact gi (Or.inr rfl)
                | exact gk (Or.inl rfl)
                | exact gk (Or.inr rfl)
                | exact g0 (Or.inl rfl)
                | exact g0 (Or.inr rfl)
                | exact gj (Or.inl rfl)
                | exact gj (Or.inr rfl)
                | exact (an h).elim
                | exact Bool.noConfusion h
  | two i k =>
    obtain ⟨⟨iK, kK⟩, ik⟩ := hi
    have gT2 : ∀ y, y < P.K → ∀ x1 x3 x5 : Bool, Nat.beq i y = x1 → Nat.beq k y = x3 → Nat.beq m y = x5 →
        (X2 r x1 x3 x5 = 1 ∨ X2 r x1 x3 x5 = -1) → Goal := by
      intro y hy x1 x3 x5 e1 e3 e5 hx
      rw [← e1, ← e3, ← e5] at hx
      exact gT y hy (pm h1 hx)
    cases Nat.decEq m i with
    | isTrue em =>
      have em' := em.symm
      subst em'
      have gi := gT2 i iK true false true (rf _) (nbeqF (Ne.symm ik)) (rf _)
      have gk := gT2 k kK false true false (nbeqF ik) (rf _) (nbeqF ik)
      rcases lt2 hr with e | e <;> rcases lt2 hr' with e' | e' <;> subst e <;> subst e' <;> cases s <;>
        first
        | exact gD (Or.inl rfl)
        | exact gD (Or.inr rfl)
        | exact gi (Or.inl rfl)
        | exact gi (Or.inr rfl)
        | exact gk (Or.inl rfl)
        | exact gk (Or.inr rfl)
        | exact (an h).elim
        | exact Bool.noConfusion h
    | isFalse mi =>
      cases Nat.decEq m k with
      | isTrue em =>
        have em' := em.symm
        subst em'
        have gi := gT2 i iK true false false (rf _) (nbeqF (Ne.symm ik)) (nbeqF (Ne.symm ik))
        have gk := gT2 k kK false true true (nbeqF ik) (rf _) (rf _)
        rcases lt2 hr with e | e <;> rcases lt2 hr' with e' | e' <;> subst e <;> subst e' <;> cases s <;>
          first
          | exact gD (Or.inl rfl)
          | exact gD (Or.inr rfl)
          | exact gi (Or.inl rfl)
          | exact gi (Or.inr rfl)
          | exact gk (Or.inl rfl)
          | exact gk (Or.inr rfl)
          | exact (an h).elim
          | exact Bool.noConfusion h
      | isFalse mk =>
        have gi := gT2 i iK true false false (rf _) (nbeqF (Ne.symm ik)) (nbeqF mi)
        have gk := gT2 k kK false true false (nbeqF ik) (rf _) (nbeqF mk)
        rcases lt2 hr with e | e <;> rcases lt2 hr' with e' | e' <;> subst e <;> subst e' <;> cases s <;>
          first
          | exact gD (Or.inl rfl)
          | exact gD (Or.inr rfl)
          | exact gi (Or.inl rfl)
          | exact gi (Or.inr rfl)
          | exact gk (Or.inl rfl)
          | exact gk (Or.inr rfl)
          | exact (an h).elim
          | exact Bool.noConfusion h
  | mis i k =>
    obtain ⟨⟨iK, kK⟩, ik⟩ := hi
    have gT2 : ∀ y, y < P.K → ∀ x1 x3 x5 : Bool, Nat.beq i y = x1 → Nat.beq k y = x3 → Nat.beq m y = x5 →
        (X2 r x1 x3 x5 = 1 ∨ X2 r x1 x3 x5 = -1) → Goal := by
      intro y hy x1 x3 x5 e1 e3 e5 hx
      rw [← e1, ← e3, ← e5] at hx
      exact gT y hy (pm h1 hx)
    cases Nat.decEq m i with
    | isTrue em =>
      have em' := em.symm
      subst em'
      have gi := gT2 i iK true false true (rf _) (nbeqF (Ne.symm ik)) (rf _)
      have gk := gT2 k kK false true false (nbeqF ik) (rf _) (nbeqF ik)
      rcases lt2 hr with e | e <;> rcases lt2 hr' with e' | e' <;> subst e <;> subst e' <;> cases s <;>
        first
        | exact gD (Or.inl rfl)
        | exact gD (Or.inr rfl)
        | exact gi (Or.inl rfl)
        | exact gi (Or.inr rfl)
        | exact gk (Or.inl rfl)
        | exact gk (Or.inr rfl)
        | exact gC (by show S.op.sub (S.op.sub (S.op.sub (v i) (v k)) S.zero) S.zero ≠ S.zero; rw [uK S, uK S]; exact fun e => hn (S.eq_of_sub e))
        | exact (an h).elim
        | exact Bool.noConfusion h
    | isFalse mi =>
      cases Nat.decEq m k with
      | isTrue em =>
        have em' := em.symm
        subst em'
        have gi := gT2 i iK true false false (rf _) (nbeqF (Ne.symm ik)) (nbeqF (Ne.symm ik))
        have gk := gT2 k kK false true true (nbeqF ik) (rf _) (rf _)
        rcases lt2 hr with e | e <;> rcases lt2 hr' with e' | e' <;> subst e <;> subst e' <;> cases s <;>
          first
          | exact gD (Or.inl rfl)
          | exact gD (Or.inr rfl)
          | exact gi (Or.inl rfl)
          | exact gi (Or.inr rfl)
          | exact gk (Or.inl rfl)
          | exact gk (Or.inr rfl)
          | exact (an h).elim
          | exact Bool.noConfusion h
      | isFalse mk =>
        have gi := gT2 i iK true false false (rf _) (nbeqF (Ne.symm ik)) (nbeqF mi)
        have gk := gT2 k kK false true false (nbeqF ik) (rf _) (nbeqF mk)
        rcases lt2 hr with e | e <;> rcases lt2 hr' with e' | e' <;> subst e <;> subst e' <;> cases s <;>
          first
          | exact gD (Or.inl rfl)
          | exact gD (Or.inr rfl)
          | exact gi (Or.inl rfl)
          | exact gi (Or.inr rfl)
          | exact gk (Or.inl rfl)
          | exact gk (Or.inr rfl)
          | exact (an h).elim
          | exact Bool.noConfusion h

theorem nz_tri (h1 : S.one ≠ S.zero) (HI : P.Idx) (HV : P.Val S v) (HG : P.Gen S v) {m : Nat} {s : Bool} {g r g' r' : Nat}
    (ha : (Lab.A m s).ok P) (hb : (Lab.B g r).ok P) (hc : (Lab.C g' r').ok P)
    (h : inc P (.A m s) (.B g r) (.C g' r') = false) : NZ S (nT P) (tri S P v (.A m s) (.B g r) (.C g' r')) := by
  cases Nat.decEq g g' with
  | isTrue e =>
    subst e
    have h' : (Nat.beq g g && incC (P.cy g) r r' m s) = false := h
    rw [beq_refl'] at h'
    exact nz_in h1 HI.1 HV.1 (HI.2 g hb.1) (HV.2 g hb.1) (HG g hb.1) ha hb.2 hc.2 h'
  | isFalse e =>
    refine triR hb.1 (pm h1 (Or.inr ?_))
    show b2 (Nat.beq g' g) - b2 (Nat.beq g g) - 0 = -1
    rw [nbeqF (Ne.symm e), beq_refl']; rfl

def dif (S : CR R) (P : Prog) (v : Nat → R) (a b : Lab) : Fm R := fsub S (kF S P v a) (kF S P v b)

theorem difD {a b : Lab} (h : S.ofInt ((tfL S P v a).d - (tfL S P v b).d) ≠ S.zero) : NZ S (nT P) (dif S P v a b) :=
  Or.inl ⟨0, Nat.succ_pos _, h⟩
theorem difT {a b : Lab} {y : Nat} (hy : y < P.K) (h : S.ofInt ((tfL S P v a).t y - (tfL S P v b).t y) ≠ S.zero) :
    NZ S (nT P) (dif S P v a b) :=
  Or.inl ⟨2*y+1, lt_T hy, by
    show S.ofInt ((tfL S P v a).co (tagOf (2*y+1)) - (tfL S P v b).co (tagOf (2*y+1))) ≠ S.zero
    rw [(tagR y).2]; exact h⟩
theorem difR {a b : Lab} {g : Nat} (hg : g < P.G) (h : S.ofInt ((tfL S P v a).r g - (tfL S P v b).r g) ≠ S.zero) :
    NZ S (nT P) (dif S P v a b) :=
  Or.inl ⟨2*g+2, lt_R hg, by
    show S.ofInt ((tfL S P v a).co (tagOf (2*g+2)) - (tfL S P v b).co (tagOf (2*g+2))) ≠ S.zero
    rw [(tagR g).1]; exact h⟩

theorem nz_BB (h1 : S.one ≠ S.zero) (hK : 0 < P.K) {g : Nat} (hi : (P.cy g).idx P.K) {r r' : Nat}
    (hr : r < (P.cy g).sz) (hr' : r' < (P.cy g).sz) (h : r ≠ r') : NZ S (nT P) (dif S P v (.B g r) (.B g r')) := by
  have gT : ∀ y, y < P.K → S.ofInt (tB (P.cy g) r y - tB (P.cy g) r' y) ≠ S.zero → NZ S (nT P) (dif S P v (.B g r) (.B g r')) :=
    fun y hy h => difT hy h
  generalize NZ S (nT P) (dif S P v (.B g r) (.B g r')) = Goal at gT ⊢
  have rf : ∀ a, Nat.beq a a = true := beq_refl'
  generalize P.cy g = c at *
  cases c with
  | four i j k =>
    obtain ⟨⟨_, jK, kK⟩, ⟨ik, jk⟩, i0, j0, k0⟩ := hi
    have gk : ∀ b, Nat.beq j k = b → (t4B r false b true false - t4B r' false b true false = 1 ∨
        t4B r false b true false - t4B r' false b true false = -1) → Goal := by
      intro b hb hx
      rw [nbeqF jk] at hb; subst hb
      refine gT k kK (pm h1 ?_)
      show t4B r (Nat.beq i k) (Nat.beq j k) (Nat.beq k k) (Nat.beq 0 k) - t4B r' (Nat.beq i k) (Nat.beq j k) (Nat.beq k k) (Nat.beq 0 k) = 1 ∨
        t4B r (Nat.beq i k) (Nat.beq j k) (Nat.beq k k) (Nat.beq 0 k) - t4B r' (Nat.beq i k) (Nat.beq j k) (Nat.beq k k) (Nat.beq 0 k) = -1
      rw [nbeqF ik, nbeqF jk, rf, nbeqF (Ne.symm k0)]; exact hx
    have g0 : (t4B r false false false true - t4B r' false false false true = 1 ∨
        t4B r false false false true - t4B r' false false false true = -1) → Goal := by
      intro hx
      refine gT 0 hK (pm h1 ?_)
      show t4B r (Nat.beq i 0) (Nat.beq j 0) (Nat.beq k 0) (Nat.beq 0 0) - t4B r' (Nat.beq i 0) (Nat.beq j 0) (Nat.beq k 0) (Nat.beq 0 0) = 1 ∨
        t4B r (Nat.beq i 0) (Nat.beq j 0) (Nat.beq k 0) (Nat.beq 0 0) - t4B r' (Nat.beq i 0) (Nat.beq j 0) (Nat.beq k 0) (Nat.beq 0 0) = -1
      rw [nbeqF i0, nbeqF j0, nbeqF k0]; exact hx
    rcases lt4 hr with e | e | e | e <;> rcases lt4 hr' with e' | e' | e' | e' <;> subst e <;> subst e' <;>
      first
      | exact absurd rfl h
      | exact gk false (nbeqF jk) (Or.inl rfl)
      | exact gk false (nbeqF jk) (Or.inr rfl)
      | exact g0 (Or.inl rfl)
      | exact g0 (Or.inr rfl)
  | two i k =>
    obtain ⟨⟨_, kK⟩, ik⟩ := hi
    have gk : (t2B r false true - t2B r' false true = 1 ∨ t2B r false true - t2B r' false true = -1) → Goal := by
      intro hx
      refine gT k kK (pm h1 ?_)
      show t2B r (Nat.beq i k) (Nat.beq k k) - t2B r' (Nat.beq i k) (Nat.beq k k) = 1 ∨
        t2B r (Nat.beq i k) (Nat.beq k k) - t2B r' (Nat.beq i k) (Nat.beq k k) = -1
      rw [nbeqF ik, rf]; exact hx
    rcases lt2 hr with e | e <;> rcases lt2 hr' with e' | e' <;> subst e <;> subst e' <;>
      first
      | exact absurd rfl h
      | exact gk (Or.inl rfl)
      | exact gk (Or.inr rfl)
  | mis i k =>
    obtain ⟨⟨_, kK⟩, ik⟩ := hi
    have gk : (t2B r false true - t2B r' false true = 1 ∨ t2B r false true - t2B r' false true = -1) → Goal := by
      intro hx
      refine gT k kK (pm h1 ?_)
      show t2B r (Nat.beq i k) (Nat.beq k k) - t2B r' (Nat.beq i k) (Nat.beq k k) = 1 ∨
        t2B r (Nat.beq i k) (Nat.beq k k) - t2B r' (Nat.beq i k) (Nat.beq k k) = -1
      rw [nbeqF ik, rf]; exact hx
    rcases lt2 hr with e | e <;> rcases lt2 hr' with e' | e' <;> subst e <;> subst e' <;>
      first
      | exact absurd rfl h
      | exact gk (Or.inl rfl)
      | exact gk (Or.inr rfl)

theorem nz_CC (h1 : S.one ≠ S.zero) (hK : 0 < P.K) {g : Nat} (hi : (P.cy g).idx P.K) {r r' : Nat}
    (hr : r < (P.cy g).sz) (hr' : r' < (P.cy g).sz) (h : r ≠ r') : NZ S (nT P) (dif S P v (.C g r) (.C g r')) := by
  have gD : (dC (P.cy g) r - dC (P.cy g) r' = 1 ∨ dC (P.cy g) r - dC (P.cy g) r' = -1) →
      NZ S (nT P) (dif S P v (.C g r) (.C g r')) := fun h => difD (pm h1 h)
  have gT : ∀ y, y < P.K → S.ofInt (tC (P.cy g) r y - tC (P.cy g) r' y) ≠ S.zero → NZ S (nT P) (dif S P v (.C g r) (.C g r')) :=
    fun y hy h => difT hy h
  generalize NZ S (nT P) (dif S P v (.C g r) (.C g r')) = Goal at gD gT ⊢
  have rf : ∀ a, Nat.beq a a = true := beq_refl'
  generalize P.cy g = c at *
  cases c with
  | four i j k =>
    obtain ⟨⟨_, jK, kK⟩, ⟨ik, jk⟩, i0, j0, k0⟩ := hi
    have gk : (t4C r false false true false - t4C r' false false true false = 1 ∨
        t4C r false false true false - t4C r' false false true false = -1) → Goal := by
      intro hx
      refine gT k kK (pm h1 ?_)
      show t4C r (Nat.beq i k) (Nat.beq j k) (Nat.beq k k) (Nat.beq 0 k) - t4C r' (Nat.beq i k) (Nat.beq j k) (Nat.beq k k) (Nat.beq 0 k) = 1 ∨
        t4C r (Nat.beq i k) (Nat.beq j k) (Nat.beq k k) (Nat.beq 0 k) - t4C r' (Nat.beq i k) (Nat.beq j k) (Nat.beq k k) (Nat.beq 0 k) = -1
      rw [nbeqF ik, nbeqF jk, rf, nbeqF (Ne.symm k0)]; exact hx
    have g0 : (t4C r false false false true - t4C r' false false false true = 1 ∨
        t4C r false false false true - t4C r' false false false true = -1) → Goal := by
      intro hx
      refine gT 0 hK (pm h1 ?_)
      show t4C r (Nat.beq i 0) (Nat.beq j 0) (Nat.beq k 0) (Nat.beq 0 0) - t4C r' (Nat.beq i 0) (Nat.beq j 0) (Nat.beq k 0) (Nat.beq 0 0) = 1 ∨
        t4C r (Nat.beq i 0) (Nat.beq j 0) (Nat.beq k 0) (Nat.beq 0 0) - t4C r' (Nat.beq i 0) (Nat.beq j 0) (Nat.beq k 0) (Nat.beq 0 0) = -1
      rw [nbeqF i0, nbeqF j0, nbeqF k0]; exact hx
    rcases lt4 hr with e | e | e | e <;> rcases lt4 hr' with e' | e' | e' | e' <;> subst e <;> subst e' <;>
      first
      | exact absurd rfl h
      | exact gD (Or.inl rfl)
      | exact gD (Or.inr rfl)
      | exact gk (Or.inl rfl)
      | exact gk (Or.inr rfl)
      | exact g0 (Or.inl rfl)
      | exact g0 (Or.inr rfl)
  | two i k =>
    rcases lt2 hr with e | e <;> rcases lt2 hr' with e' | e' <;> subst e <;> subst e' <;>
      first
      | exact absurd rfl h
      | exact gD (Or.inl rfl)
      | exact gD (Or.inr rfl)
  | mis i k =>
    rcases lt2 hr with e | e <;> rcases lt2 hr' with e' | e' <;> subst e <;> subst e' <;>
      first
      | exact absurd rfl h
      | exact gD (Or.inl rfl)
      | exact gD (Or.inr rfl)

theorem nz_pair (h1 : S.one ≠ S.zero) (HI : P.Idx) {x y : Lab} (hx : x.ok P) (hy : y.ok P) (hl : sameLine x y) (h : x ≠ y) :
    NZ S (nT P) (dif S P v x y) := by
  cases x with
  | O => exact hl.elim
  | A m s => cases y with
    | O => exact hl.elim
    | B _ _ => exact hl.elim
    | C _ _ => exact hl.elim
    | A m' s' =>
      cases Nat.decEq m m' with
      | isFalse e =>
        refine difT hx (pm h1 (Or.inl ?_))
        show b2 (Nat.beq m m) - b2 (Nat.beq m' m) = 1
        rw [beq_refl', nbeqF (Ne.symm e)]; rfl
      | isTrue e =>
        subst e
        refine difD (pm h1 ?_)
        cases s <;> cases s' <;> first | exact absurd rfl h | exact Or.inl rfl | exact Or.inr rfl
  | B g r => cases y with
    | O => exact hl.elim
    | A _ _ => exact hl.elim
    | C _ _ => exact hl.elim
    | B g' r' =>
      cases Nat.decEq g g' with
      | isFalse e =>
        refine difR hx.1 (pm h1 (Or.inl ?_))
        show b2 (Nat.beq g g) - b2 (Nat.beq g' g) = 1
        rw [beq_refl', nbeqF (Ne.symm e)]; rfl
      | isTrue e => subst e; exact nz_BB h1 HI.1 (HI.2 g hx.1) hx.2 hy.2 (fun e => h (by rw [e]))
  | C g r => cases y with
    | O => exact hl.elim
    | A _ _ => exact hl.elim
    | B _ _ => exact hl.elim
    | C g' r' =>
      cases Nat.decEq g g' with
      | isFalse e =>
        refine difR hx.1 (pm h1 (Or.inl ?_))
        show b2 (Nat.beq g g) - b2 (Nat.beq g' g) = 1
        rw [beq_refl', nbeqF (Ne.symm e)]; rfl
      | isTrue e => subst e; exact nz_CC h1 HI.1 (HI.2 g hx.1) hx.2 hy.2 (fun e => h (by rw [e]))

end
end SignP
