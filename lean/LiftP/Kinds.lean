import LiftP.Farkas
import LiftP.QAdic
set_option genInjectivity false
set_option genCtorIdx false
set_option linter.unusedVariables false
namespace LiftP
open DesignKit

def decAux : Nat → List Int → Pol
  | 0, _ => []
  | n+1, l =>
    match l with
    | [] => []
    | c :: l1 =>
      match l1 with
      | [] => []
      | a :: l2 =>
        match l2 with
        | [] => []
        | b :: l3 =>
          match l3 with
          | [] => []
          | d :: rest => (⟨a.toNat, b.toNat, d.toNat⟩, c) :: decAux n rest

def decP (l : List Int) : Pol := decAux l.length l

inductive Dec where
  | good
  | fail (pts : List (V3 Int)) (T : List FRow)
  | enum

def Dec.isFail : Dec → Bool
  | .good => false
  | .fail _ _ => true
  | .enum => false

inductive Kind where
  | emp (e : ECert)
  | sing (s : SCert) (qc : QCert) (d7 d11 d23 d37 : Dec)
  | free (ch : Chart) (q : Nat) (e0 : Env Int)

def X4 : List Nat := [7, 11, 23, 37]

noncomputable def decOK (p : Nat) (C : Cfg) (s : SCert) : Dec → Bool
  | .good => goodAt p s.alts
  | .fail pts T => srB p C pts && farkasB p C pts T
  | .enum => enumNS p C s.ch s.f

noncomputable def kindOK (C : Cfg) : Kind → Bool
  | .emp e => e.ok C && allLt7 (flat e.fss)
  | .sing s qc d7 d11 d23 d37 => s.ok C && (altSafe X4 s.alts && (qadOK C s qc && (primeB qc.q &&
      (decOK 7 C s d7 && (decOK 11 C s d11 && (decOK 23 C s d23 && decOK 37 C s d37))))))
  | .free ch q e0 => freeOK C ch && (qadFreeOK C ch q e0 && primeB q)

def Kind.isEmp : Kind → Bool
  | .emp _ => true
  | .sing _ _ _ _ _ _ => false
  | .free _ _ _ => false

def Kind.noSRat (p : Nat) : Kind → Bool
  | .emp e => !memN p (flat e.fss)
  | .sing _ _ _ _ _ _ => false
  | .free _ _ _ => false

def Kind.failAt (p : Nat) : Kind → Bool
  | .emp _ => false
  | .sing _ _ d7 d11 d23 d37 => (Nat.beq p 7 && d7.isFail) || ((Nat.beq p 11 && d11.isFail) ||
      ((Nat.beq p 23 && d23.isFail) || (Nat.beq p 37 && d37.isFail)))
  | .free _ _ _ => false

theorem not_fails {p : Nat} {C : Cfg} (h : ∀ P, SRp p C P → Lift2 p C P) : ¬ FailsAt p C :=
  fun ⟨P, hP, hn⟩ => hn (h P hP)

theorem kind_lift_gen {C : Cfg} {k : Kind} (h : kindOK C k = true) {p : Nat} (hp : IsPrime p) (h7 : 7 ≤ p)
    (hX : memN p X4 = false) : ∀ P, SRp p C P → Lift2 p C P := by
  cases k with
  | emp e =>
    have h1 := andT h
    intro P hP
    exact absurd hP (ECert.noSRp h1.1 hp (lt7_not_mem h7 h1.2) P)
  | sing s qc d7 d11 d23 d37 =>
    have h1 := andT h
    have h2 := andT h1.2
    exact SCert.lift_gen h1.1 h2.1 hp h7 hX
  | free ch q e0 =>
    have h1 := andT h
    exact free_lift h1.1 hp

theorem dec_sound {C : Cfg} {s : SCert} (hs : s.ok C = true) {p : Nat} (hp : IsPrime p) (h7 : 7 ≤ p)
    {d : Dec} (hd : decOK p C s d = true) : (FailsAt p C ↔ d.isFail = true) := by
  cases d with
  | good =>
    have hl := SCert.lift_at hs hp h7 hd
    exact ⟨fun hf => absurd hf (not_fails hl), fun e => absurd e (fun e' => Bool.noConfusion e')⟩
  | fail pts T =>
    have h1 := andT hd
    have hp0 : 0 < p := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hp.1
    exact ⟨fun _ => rfl, fun _ => ⟨ptL pts, srB_sound hp0 h1.1, farkas_noLift hp h1.2⟩⟩
  | enum =>
    have hl := SCert.lift hs hp h7 (ns_of_enum hp hd)
    exact ⟨fun hf => absurd hf (not_fails hl), fun e => absurd e (fun e' => Bool.noConfusion e')⟩

theorem prime7 : IsPrime 7 := primeB_spec (by decide +kernel)
theorem prime11 : IsPrime 11 := primeB_spec (by decide +kernel)
theorem prime23 : IsPrime 23 := primeB_spec (by decide +kernel)
theorem prime37 : IsPrime 37 := primeB_spec (by decide +kernel)

theorem kind_at {C : Cfg} {k : Kind} (h : kindOK C k = true) {p : Nat} (hp : IsPrime p) (h7 : 7 ≤ p)
    (sel : SCert → Dec → Dec → Dec → Dec → Dec)
    (hsel : ∀ s qc d7 d11 d23 d37, (Kind.sing s qc d7 d11 d23 d37).failAt p = (sel s d7 d11 d23 d37).isFail)
    (hdec : ∀ s qc d7 d11 d23 d37, kindOK C (Kind.sing s qc d7 d11 d23 d37) = true →
      decOK p C s (sel s d7 d11 d23 d37) = true) :
    (FailsAt p C ↔ k.failAt p = true) := by
  cases k with
  | emp e =>
    have h1 := andT h
    have hn : ¬ FailsAt p C := fun ⟨P, hP, _⟩ => ECert.noSRp h1.1 hp (lt7_not_mem h7 h1.2) P hP
    exact ⟨fun hf => absurd hf hn, fun e => absurd e (fun e' => Bool.noConfusion e')⟩
  | sing s qc d7 d11 d23 d37 =>
    rw [hsel]
    exact dec_sound (andT h).1 hp h7 (hdec s qc d7 d11 d23 d37 h)
  | free ch q e0 =>
    have hn : ¬ FailsAt p C := not_fails (free_lift (andT h).1 hp)
    exact ⟨fun hf => absurd hf hn, fun e => absurd e (fun e' => Bool.noConfusion e')⟩

theorem orF (b : Bool) : (b || false) = b := by cases b <;> rfl

theorem kind_at7 {C : Cfg} {k : Kind} (h : kindOK C k = true) : (FailsAt 7 C ↔ k.failAt 7 = true) :=
  kind_at h prime7 (Nat.le_refl 7) (fun _ d _ _ _ => d)
    (fun _ _ d7 _ _ _ => orF _)
    (fun _ _ _ _ _ _ hk => (andT (andT (andT (andT (andT hk).2).2).2).2).1)

theorem kind_at11 {C : Cfg} {k : Kind} (h : kindOK C k = true) : (FailsAt 11 C ↔ k.failAt 11 = true) :=
  kind_at h prime11 (Nat.le_of_ble_eq_true rfl) (fun _ _ d _ _ => d)
    (fun _ _ _ d11 _ _ => orF _)
    (fun _ _ _ _ _ _ hk => (andT (andT (andT (andT (andT (andT hk).2).2).2).2).2).1)

theorem kind_at23 {C : Cfg} {k : Kind} (h : kindOK C k = true) : (FailsAt 23 C ↔ k.failAt 23 = true) :=
  kind_at h prime23 (Nat.le_of_ble_eq_true rfl) (fun _ _ _ d _ => d)
    (fun _ _ _ _ d23 _ => orF _)
    (fun _ _ _ _ _ _ hk => (andT (andT (andT (andT (andT (andT (andT hk).2).2).2).2).2).2).1)

theorem kind_at37 {C : Cfg} {k : Kind} (h : kindOK C k = true) : (FailsAt 37 C ↔ k.failAt 37 = true) :=
  kind_at h prime37 (Nat.le_of_ble_eq_true rfl) (fun _ _ _ _ d => d)
    (fun _ _ _ _ _ d37 => rfl)
    (fun _ _ _ _ _ _ hk => (andT (andT (andT (andT (andT (andT (andT hk).2).2).2).2).2).2).2)

theorem kind_emp {C : Cfg} {k : Kind} (h : kindOK C k = true) (he : k.isEmp = true) :
    Empty0 C ∧ ∀ p, IsPrime p → 7 ≤ p → ∀ P, ¬ SRp p C P := by
  cases k with
  | emp e =>
    have h1 := andT h
    exact ⟨ECert.empty0 h1.1, fun p hp h7 => ECert.noSRp h1.1 hp (lt7_not_mem h7 h1.2)⟩
  | sing s qc d7 d11 d23 d37 => exact absurd he (fun e' => Bool.noConfusion e')
  | free ch q e0 => exact absurd he (fun e' => Bool.noConfusion e')

theorem kind_qad {C : Cfg} {k : Kind} (h : kindOK C k = true) (he : k.isEmp = false) :
    ∃ q, IsPrime q ∧ QAd q C := by
  cases k with
  | emp e => exact absurd he (fun e' => Bool.noConfusion e')
  | sing s qc d7 d11 d23 d37 =>
    have h1 := andT h
    have h2 := andT h1.2
    have h3 := andT h2.2
    have h4 := andT h3.2
    exact ⟨qc.q, primeB_spec h4.1, qad_single h3.1⟩
  | free ch q e0 =>
    have h1 := andT h
    have h2 := andT h1.2
    exact ⟨q, primeB_spec h2.2, qad_free h2.1⟩

theorem kind_noSR {C : Cfg} {k : Kind} (h : kindOK C k = true) {p : Nat} (hp : IsPrime p)
    (hn : k.noSRat p = true) : ∀ P, ¬ SRp p C P := by
  cases k with
  | emp e => exact ECert.noSRp (andT h).1 hp (notT hn)
  | sing s qc d7 d11 d23 d37 => exact absurd hn (fun e' => Bool.noConfusion e')
  | free ch q e0 => exact absurd hn (fun e' => Bool.noConfusion e')

structure TD where
  C : Cfg
  k : Kind

noncomputable def allOK : List TD → Bool
  | [] => true
  | t :: l => kindOK t.C t.k && allOK l

theorem allOK_cons {t : TD} {l : List TD} (h1 : kindOK t.C t.k = true) (h2 : allOK l = true) :
    allOK (t :: l) = true := by
  show (kindOK t.C t.k && allOK l) = true
  rw [h1, h2]; rfl

theorem allOK_app : ∀ {l m : List TD}, allOK l = true → allOK m = true → allOK (l ++ m) = true
  | [], _, _, hm => hm
  | t :: l, m, hl, hm => allOK_cons (andT hl).1 (allOK_app (andT hl).2 hm)

def dTD : TD := ⟨⟨0, []⟩, .free ⟨0, 0, 0, 0, []⟩ 0 ⟨0, 0, 0⟩⟩

theorem allOK_nth : ∀ {l : List TD}, allOK l = true → ∀ k, k < l.length → kindOK (nthD dTD l k).C (nthD dTD l k).k = true
  | [], _, k, hk => absurd hk (Nat.not_lt_zero k)
  | t :: l, h, 0, _ => (andT h).1
  | t :: l, h, k+1, hk => allOK_nth (andT h).2 k (Nat.lt_of_succ_lt_succ hk)

end LiftP
