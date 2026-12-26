import LiftP.Main
set_option genInjectivity false
set_option genCtorIdx false
namespace Radix
open LiftP DesignKit

def Simple (C : Cfg) : Prop :=
  ∀ i j, i < C.n → j < C.n → i ≠ j → ∃ k, Tri C i j k ∧ ¬ OnLine C i j k

def Distinct (p n : Nat) (P : Nat → V3 Int) : Prop :=
  ∀ i j, i < n → j < n → i ≠ j → ¬ PEqp p (P i) (P j)

def Q44S (p : Nat) (C : Cfg) : Prop := Simple C ∧ Q44 p C

def crI (u v : V3 Int) : V3 Int := cross intCR.op u v

def ZC (p : Nat) (u v : V3 Int) : Prop :=
  Cg p (crI u v).x 0 ∧ Cg p (crI u v).y 0 ∧ Cg p (crI u v).z 0

theorem adj_x (u v t w : V3 Int) :
    Int.mul w.x (det3 intCR.op u v t) = intCR.op.add (intCR.op.add
      (intCR.op.mul (dot intCR.op u w) (cross intCR.op v t).x) (intCR.op.mul (dot intCR.op v w) (cross intCR.op t u).x))
      (intCR.op.mul (dot intCR.op t w) (cross intCR.op u v).x) :=
  ringR intCR (envV intCR [u, v, t, w]) (eop.mul (vE 3).x (det3 eop (vE 0) (vE 1) (vE 2)))
    (eop.add (eop.add (eop.mul (dot eop (vE 0) (vE 3)) (cross eop (vE 1) (vE 2)).x)
      (eop.mul (dot eop (vE 1) (vE 3)) (cross eop (vE 2) (vE 0)).x))
      (eop.mul (dot eop (vE 2) (vE 3)) (cross eop (vE 0) (vE 1)).x)) (by decide +kernel)
theorem adj_y (u v t w : V3 Int) :
    Int.mul w.y (det3 intCR.op u v t) = intCR.op.add (intCR.op.add
      (intCR.op.mul (dot intCR.op u w) (cross intCR.op v t).y) (intCR.op.mul (dot intCR.op v w) (cross intCR.op t u).y))
      (intCR.op.mul (dot intCR.op t w) (cross intCR.op u v).y) :=
  ringR intCR (envV intCR [u, v, t, w]) (eop.mul (vE 3).y (det3 eop (vE 0) (vE 1) (vE 2)))
    (eop.add (eop.add (eop.mul (dot eop (vE 0) (vE 3)) (cross eop (vE 1) (vE 2)).y)
      (eop.mul (dot eop (vE 1) (vE 3)) (cross eop (vE 2) (vE 0)).y))
      (eop.mul (dot eop (vE 2) (vE 3)) (cross eop (vE 0) (vE 1)).y)) (by decide +kernel)
theorem adj_z (u v t w : V3 Int) :
    Int.mul w.z (det3 intCR.op u v t) = intCR.op.add (intCR.op.add
      (intCR.op.mul (dot intCR.op u w) (cross intCR.op v t).z) (intCR.op.mul (dot intCR.op v w) (cross intCR.op t u).z))
      (intCR.op.mul (dot intCR.op t w) (cross intCR.op u v).z) :=
  ringR intCR (envV intCR [u, v, t, w]) (eop.mul (vE 3).z (det3 eop (vE 0) (vE 1) (vE 2)))
    (eop.add (eop.add (eop.mul (dot eop (vE 0) (vE 3)) (cross eop (vE 1) (vE 2)).z)
      (eop.mul (dot eop (vE 1) (vE 3)) (cross eop (vE 2) (vE 0)).z))
      (eop.mul (dot eop (vE 2) (vE 3)) (cross eop (vE 0) (vE 1)).z)) (by decide +kernel)

theorem cross_self_x (u : V3 Int) : (cross intCR.op u u).x = 0 :=
  ringR intCR (envV intCR [u]) (cross eop (vE 0) (vE 0)).x (.c 0) (by decide +kernel)
theorem cross_self_y (u : V3 Int) : (cross intCR.op u u).y = 0 :=
  ringR intCR (envV intCR [u]) (cross eop (vE 0) (vE 0)).y (.c 0) (by decide +kernel)
theorem cross_self_z (u : V3 Int) : (cross intCR.op u u).z = 0 :=
  ringR intCR (envV intCR [u]) (cross eop (vE 0) (vE 0)).z (.c 0) (by decide +kernel)

theorem cg_of_zdvd {p : Nat} {a b : Int} (h : (p : Int) ∣ a - b) : Cg p a b := by
  obtain ⟨c, hc⟩ := h; exact ⟨c, hc⟩

section
variable {p : Nat} (hp : IsPrime p)
include hp

theorem det_of_fun {u v t w : V3 Int} (hw : ¬ (Cg p w.x 0 ∧ Cg p w.y 0 ∧ Cg p w.z 0))
    (hu : Cg p (dot intCR.op u w) 0) (hv : Cg p (dot intCR.op v w) 0) (ht : Cg p (dot intCR.op t w) 0) :
    Cg p (det3 intCR.op u v t) 0 := by
  let W := resP p hp
  have key : ∀ c : Int, Cg p (Int.mul c (det3 intCR.op u v t)) 0 → ¬ Cg p c 0 → Cg p (det3 intCR.op u v t) 0 :=
    fun c h hc => (resP_prime hp c _ h).elim (fun h' => absurd h' hc) id
  have comb : ∀ a b d : Int, Cg p (intCR.op.add (intCR.op.add (intCR.op.mul (dot intCR.op u w) a)
      (intCR.op.mul (dot intCR.op v w) b)) (intCR.op.mul (dot intCR.op t w) d)) 0 := fun a b d =>
    W.Zadd _ _ (W.Zadd _ _ (Res.Zmul' W a hu) (Res.Zmul' W b hv)) (Res.Zmul' W d ht)
  cases W.Zem w.x with
  | inr h => exact key w.x (by rw [adj_x]; exact comb _ _ _) h
  | inl hx =>
    cases W.Zem w.y with
    | inr h => exact key w.y (by rw [adj_y]; exact comb _ _ _) h
    | inl hy =>
      cases W.Zem w.z with
      | inr h => exact key w.z (by rw [adj_z]; exact comb _ _ _) h
      | inl hz => exact absurd ⟨hx, hy, hz⟩ hw

theorem ZC_of_PEqp {u v : V3 Int} (h : PEqp p u v) : ZC p u v := by
  let W := resP p hp
  obtain ⟨a, b, ha, hb, hx, hy, hz⟩ := h
  have ha' : ¬ W.Z a := fun h' => ha (cg_zero_iff_r h')
  have hb' : ¬ W.Z b := fun h' => hb (cg_zero_iff_r h')
  have hc : W.Cg3 (smul intCR.op a u) (smul intCR.op b v) :=
    ⟨cgW hp (cg_of_zdvd hx), cgW hp (cg_of_zdvd hy), cgW hp (cg_of_zdvd hz)⟩
  have h1 := Res.Cg3_cross W hc (Res.Cg3.rfl' W (smul intCR.op b v))
  rw [cross_smul] at h1
  have hab : ¬ W.Z (intCR.op.mul a b) := W.U_mul ha' hb'
  have e0 : W.Z (0 : Int) := W.Z0
  have hx1 : W.Z (Int.mul (intCR.op.mul a b) (cross intCR.op u v).x) :=
    Res.Cg.Z W h1.1 (by rw [cross_self_x]; exact e0)
  have hy1 : W.Z (Int.mul (intCR.op.mul a b) (cross intCR.op u v).y) :=
    Res.Cg.Z W h1.2.1 (by rw [cross_self_y]; exact e0)
  have hz1 : W.Z (Int.mul (intCR.op.mul a b) (cross intCR.op u v).z) :=
    Res.Cg.Z W h1.2.2 (by rw [cross_self_z]; exact e0)
  exact ⟨W.Z_cancel hab hx1, W.Z_cancel hab hy1, W.Z_cancel hab hz1⟩

end

theorem Distinct.of_ZC {p n : Nat} (hp : IsPrime p) {P : Nat → V3 Int}
    (h : ∀ i j, i < n → j < n → i ≠ j → ¬ ZC p (P i) (P j)) : Distinct p n P :=
  fun i j hi hj hij he => h i j hi hj hij (ZC_of_PEqp hp he)

def filtN (g : Nat → Bool) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n+1, acc => filtN g n (match g n with | true => n :: acc | false => acc)

theorem filtN_acc {g : Nat → Bool} : ∀ {n : Nat} {acc : List Nat} {k : Nat}, k ∈ acc → k ∈ filtN g n acc
  | 0, _, _, h => h
  | n+1, acc, k, h => by
    show k ∈ filtN g n (match g n with | true => n :: acc | false => acc)
    apply filtN_acc
    cases g n with
    | true => exact List.Mem.tail _ h
    | false => exact h

theorem filtN_mem {g : Nat → Bool} : ∀ {n : Nat} {acc : List Nat} {k : Nat}, k < n → g k = true → k ∈ filtN g n acc
  | 0, _, k, hk, _ => absurd hk (Nat.not_lt_zero k)
  | n+1, acc, k, hk, hg => by
    show k ∈ filtN g n (match g n with | true => n :: acc | false => acc)
    cases lt_cases_succ hk with
    | inl h => exact filtN_mem h hg
    | inr h => subst h; rw [hg]; exact filtN_acc (List.Mem.head _)

theorem filtN_inv {g : Nat → Bool} : ∀ {n : Nat} {acc : List Nat} {k : Nat}, k ∈ filtN g n acc →
    (k < n ∧ g k = true) ∨ k ∈ acc
  | 0, _, _, h => Or.inr h
  | n+1, acc, k, h => by
    have h' : k ∈ filtN g n (match g n with | true => n :: acc | false => acc) := h
    cases filtN_inv h' with
    | inl h1 => exact Or.inl ⟨Nat.lt_succ_of_lt h1.1, h1.2⟩
    | inr h1 =>
      cases hg : g n with
      | false => rw [hg] at h1; exact Or.inr h1
      | true =>
        rw [hg] at h1
        have h2 : k ∈ n :: acc := h1
        cases h2 with
        | head => exact Or.inl ⟨Nat.lt_succ_self _, hg⟩
        | tail _ h3 => exact Or.inr h3

def exN (g : Nat → Bool) : Nat → Bool
  | 0 => false
  | n+1 => g n || exN g n

theorem exN_of {g : Nat → Bool} : ∀ {n k : Nat}, k < n → g k = true → exN g n = true
  | 0, k, hk, _ => absurd hk (Nat.not_lt_zero k)
  | n+1, k, hk, hg => by
    show (g n || exN g n) = true
    cases lt_cases_succ hk with
    | inl h => rw [exN_of h hg]; cases g n <;> rfl
    | inr h => subst h; rw [hg]; rfl

theorem allN_of {g : Nat → Bool} : ∀ {n : Nat}, (∀ k, k < n → g k = true) → allN g n = true
  | 0, _ => rfl
  | n+1, h => by
    show (g n && allN g n) = true
    rw [h n (Nat.lt_succ_self n), allN_of (fun k hk => h k (Nat.lt_succ_of_lt hk))]; rfl

theorem least {g : Nat → Bool} : ∀ n : Nat, (∃ k, k < n ∧ g k = true) →
    ∃ a, a < n ∧ g a = true ∧ ∀ m, m < a → g m = false
  | 0, ⟨k, hk, _⟩ => absurd hk (Nat.not_lt_zero k)
  | n+1, ⟨k, hk, hg⟩ => by
    cases hb : exN g n with
    | true =>
      have ex : ∀ m, exN g m = true → ∃ k, k < m ∧ g k = true := by
        intro m
        induction m with
        | zero => exact fun h => absurd h (fun e => Bool.noConfusion e)
        | succ m ih =>
          intro h
          cases orT h with
          | inl h1 => exact ⟨m, Nat.lt_succ_self m, h1⟩
          | inr h1 => obtain ⟨k, hk, hgk⟩ := ih h1; exact ⟨k, Nat.lt_succ_of_lt hk, hgk⟩
      obtain ⟨a, ha, h1, h2⟩ := least n (ex n hb)
      exact ⟨a, Nat.lt_succ_of_lt ha, h1, h2⟩
    | false =>
      have none : ∀ m, m < n → g m = false := by
        intro m hm
        cases hg' : g m with
        | false => rfl
        | true => rw [exN_of hm hg'] at hb; exact Bool.noConfusion hb
      cases lt_cases_succ hk with
      | inl h => rw [none k h] at hg; exact Bool.noConfusion hg
      | inr h => subst h; exact ⟨k, Nat.lt_succ_self k, hg, none⟩

def onB (p : Nat) (P : Nat → V3 Int) (a b k : Nat) : Bool := dvdB p (det3Z (P a) (P b) (P k))

def lineAt (p n : Nat) (P : Nat → V3 Int) (a b : Nat) : List Nat := filtN (onB p P a b) n []

def firstB (p n : Nat) (P : Nat → V3 Int) (a b : Nat) : Bool :=
  allN (fun m => Nat.beq m a || !onB p P a b m) b && exN (fun c => Nat.blt b c && onB p P a b c) n

def linesB (p n : Nat) (P : Nat → V3 Int) (b : Nat) : Nat → List (List Nat) → List (List Nat)
  | 0, acc => acc
  | a+1, acc => linesB p n P b a (match firstB p n P a b with | true => lineAt p n P a b :: acc | false => acc)

def linesN (p n : Nat) (P : Nat → V3 Int) : Nat → List (List Nat) → List (List Nat)
  | 0, acc => acc
  | b+1, acc => linesN p n P b (linesB p n P b b acc)

def cfgOf (p n : Nat) (P : Nat → V3 Int) : Cfg := ⟨n, linesN p n P n []⟩

theorem linesB_acc {p n : Nat} {P : Nat → V3 Int} {b : Nat} : ∀ {m : Nat} {acc : List (List Nat)} {l : List Nat},
    l ∈ acc → l ∈ linesB p n P b m acc
  | 0, _, _, h => h
  | a+1, acc, l, h => by
    show l ∈ linesB p n P b a (match firstB p n P a b with | true => lineAt p n P a b :: acc | false => acc)
    apply linesB_acc
    cases firstB p n P a b with
    | true => exact List.Mem.tail _ h
    | false => exact h

theorem linesB_mem {p n : Nat} {P : Nat → V3 Int} {b : Nat} : ∀ {m : Nat} {acc : List (List Nat)} {a : Nat},
    a < m → firstB p n P a b = true → lineAt p n P a b ∈ linesB p n P b m acc
  | 0, _, a, h, _ => absurd h (Nat.not_lt_zero a)
  | m+1, acc, a, h, hf => by
    show _ ∈ linesB p n P b m (match firstB p n P m b with | true => lineAt p n P m b :: acc | false => acc)
    cases lt_cases_succ h with
    | inl h => exact linesB_mem h hf
    | inr h => subst h; rw [hf]; exact linesB_acc (List.Mem.head _)

theorem linesB_inv {p n : Nat} {P : Nat → V3 Int} {b : Nat} : ∀ {m : Nat} {acc : List (List Nat)} {l : List Nat},
    l ∈ linesB p n P b m acc → (∃ a, a < m ∧ l = lineAt p n P a b) ∨ l ∈ acc
  | 0, _, _, h => Or.inr h
  | m+1, acc, l, h => by
    have h' : l ∈ linesB p n P b m (match firstB p n P m b with | true => lineAt p n P m b :: acc | false => acc) := h
    cases linesB_inv h' with
    | inl h1 => obtain ⟨a, ha, e⟩ := h1; exact Or.inl ⟨a, Nat.lt_succ_of_lt ha, e⟩
    | inr h1 =>
      cases hf : firstB p n P m b with
      | false => rw [hf] at h1; exact Or.inr h1
      | true =>
        rw [hf] at h1
        have h2 : l ∈ lineAt p n P m b :: acc := h1
        cases h2 with
        | head => exact Or.inl ⟨m, Nat.lt_succ_self m, rfl⟩
        | tail _ h3 => exact Or.inr h3

theorem linesN_acc {p n : Nat} {P : Nat → V3 Int} : ∀ {m : Nat} {acc : List (List Nat)} {l : List Nat},
    l ∈ acc → l ∈ linesN p n P m acc
  | 0, _, _, h => h
  | b+1, acc, l, h => by
    show l ∈ linesN p n P b (linesB p n P b b acc)
    exact linesN_acc (linesB_acc h)

theorem linesN_mem {p n : Nat} {P : Nat → V3 Int} : ∀ {m : Nat} {acc : List (List Nat)} {a b : Nat},
    b < m → a < b → firstB p n P a b = true → lineAt p n P a b ∈ linesN p n P m acc
  | 0, _, _, b, h, _, _ => absurd h (Nat.not_lt_zero b)
  | m+1, acc, a, b, h, hab, hf => by
    show _ ∈ linesN p n P m (linesB p n P m m acc)
    cases lt_cases_succ h with
    | inl h => exact linesN_mem h hab hf
    | inr h => subst h; exact linesN_acc (linesB_mem hab hf)

theorem linesN_inv {p n : Nat} {P : Nat → V3 Int} : ∀ {m : Nat} {acc : List (List Nat)} {l : List Nat},
    l ∈ linesN p n P m acc → (∃ a b, a < b ∧ b < m ∧ l = lineAt p n P a b) ∨ l ∈ acc
  | 0, _, _, h => Or.inr h
  | m+1, acc, l, h => by
    cases linesN_inv (m := m) h with
    | inl h1 => obtain ⟨a, b, hab, hb, e⟩ := h1; exact Or.inl ⟨a, b, hab, Nat.lt_succ_of_lt hb, e⟩
    | inr h1 =>
      cases linesB_inv h1 with
      | inl h2 => obtain ⟨a, ha, e⟩ := h2; exact Or.inl ⟨a, m, ha, Nat.lt_succ_self m, e⟩
      | inr h2 => exact Or.inr h2

theorem lineAt_mem {p n : Nat} (hp0 : 0 < p) {P : Nat → V3 Int} {a b k : Nat} :
    k ∈ lineAt p n P a b → k < n ∧ Cg p (dot intCR.op (P k) (crI (P a) (P b))) 0 := by
  intro h
  cases filtN_inv h with
  | inr h => exact nomatch h
  | inl h =>
    refine ⟨h.1, ?_⟩
    have h1 : Cg p (det3Z (P a) (P b) (P k)) 0 := dvdB_true hp0 h.2
    rw [det3Z_eq, ← det_cyc, ← det_cyc] at h1
    exact h1

theorem dvdB_of {p : Nat} (hp0 : 0 < p) {a : Int} (h : Cg p a 0) : dvdB p a = true := by
  cases hb : dvdB p a with
  | true => rfl
  | false => exact absurd h (dvdB_false hp0 hb)

theorem onB_of {p : Nat} (hp0 : 0 < p) {P : Nat → V3 Int} {a b k : Nat}
    (h : Cg p (det3 intCR.op (P a) (P b) (P k)) 0) : onB p P a b k = true := by
  apply dvdB_of hp0; rw [det3Z_eq]; exact h

theorem onB_to {p : Nat} (hp0 : 0 < p) {P : Nat → V3 Int} {a b k : Nat} (h : onB p P a b k = true) :
    Cg p (det3 intCR.op (P a) (P b) (P k)) 0 := by
  have h1 : Cg p (det3Z (P a) (P b) (P k)) 0 := dvdB_true hp0 h
  rw [det3Z_eq] at h1; exact h1

theorem det_fun {p : Nat} {u v t : V3 Int} (h : Cg p (det3 intCR.op u v t) 0) :
    Cg p (dot intCR.op t (crI u v)) 0 := by
  rw [← det_cyc, ← det_cyc] at h; exact h

theorem det_rep1 (u v : V3 Int) : det3 intCR.op u v u = 0 :=
  ringR intCR (envV intCR [u, v]) (det3 eop (vE 0) (vE 1) (vE 0)) (.c 0) (by decide +kernel)
theorem det_rep2 (u v : V3 Int) : det3 intCR.op u v v = 0 :=
  ringR intCR (envV intCR [u, v]) (det3 eop (vE 0) (vE 1) (vE 1)) (.c 0) (by decide +kernel)
theorem det_rep3 (u v : V3 Int) : det3 intCR.op u u v = 0 :=
  ringR intCR (envV intCR [u, v]) (det3 eop (vE 0) (vE 0) (vE 1)) (.c 0) (by decide +kernel)

theorem cg0 (p : Nat) : Cg p 0 0 := Cg.refl p 0

section
variable {p : Nat} (hp : IsPrime p) {n : Nat} {P : Nat → V3 Int}
  (hd : ∀ i j, i < n → j < n → i ≠ j → ¬ ZC p (P i) (P j))
include hp hd

theorem det_of_line {a b i j k : Nat} (ha : a < n) (hb : b < n) (hab : a ≠ b)
    (hi : Cg p (det3 intCR.op (P a) (P b) (P i)) 0) (hj : Cg p (det3 intCR.op (P a) (P b) (P j)) 0)
    (hk : Cg p (det3 intCR.op (P a) (P b) (P k)) 0) : Cg p (det3 intCR.op (P i) (P j) (P k)) 0 :=
  det_of_fun hp (hd a b ha hb hab) (det_fun hi) (det_fun hj) (det_fun hk)

theorem det_of_onLine {i j k : Nat} (h : OnLine (cfgOf p n P) i j k) : Cg p (det3 intCR.op (P i) (P j) (P k)) 0 := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hp.1
  obtain ⟨l, hl, hi, hj, hk⟩ := h
  cases linesN_inv (m := n) hl with
  | inr h => exact nomatch h
  | inl h =>
    obtain ⟨a, b, hab, hb, e⟩ := h
    subst e
    exact det_of_fun hp (hd a b (Nat.lt_trans hab hb) hb (Nat.ne_of_lt hab)) (lineAt_mem hp0 hi).2
      (lineAt_mem hp0 hj).2 (lineAt_mem hp0 hk).2

theorem onLine_of_det {i j k : Nat} (hT : i < n ∧ j < n ∧ k < n ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k)
    (h : Cg p (det3 intCR.op (P i) (P j) (P k)) 0) : OnLine (cfgOf p n P) i j k := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hp.1
  obtain ⟨hi, hj, hk, ij, ik, jk⟩ := hT

  have gi : onB p P i j i = true := onB_of hp0 (by rw [det_rep1]; exact cg0 p)
  have gj : onB p P i j j = true := onB_of hp0 (by rw [det_rep2]; exact cg0 p)
  have gk : onB p P i j k = true := onB_of hp0 h
  obtain ⟨a, ha, ga, la⟩ := least (g := onB p P i j) n ⟨i, hi, gi⟩
  have ex2 : ∃ m, m < n ∧ (onB p P i j m && !Nat.beq m a) = true := by
    cases hb : Nat.beq i a with
    | false => exact ⟨i, hi, by rw [gi, hb]; rfl⟩
    | true =>
      have e : i = a := Nat.eq_of_beq_eq_true hb
      refine ⟨j, hj, ?_⟩
      cases hb' : Nat.beq j a with
      | false => rw [gj]; rfl
      | true => exact absurd (e.trans (Nat.eq_of_beq_eq_true hb').symm) ij
  obtain ⟨b, hb, gb', lb⟩ := least (g := fun m => onB p P i j m && !Nat.beq m a) n ex2
  have gb := (andT gb').1
  have nba : b ≠ a := beqF (andT gb').2
  have hab : a < b := by
    cases Nat.lt_or_ge a b with
    | inl h => exact h
    | inr h =>
      have hlt : b < a := Nat.lt_of_le_of_ne h nba
      have := la b hlt
      rw [gb] at this; exact Bool.noConfusion this

  have same : ∀ m, onB p P i j m = true → onB p P a b m = true := fun m hm =>
    onB_of hp0 (det_of_line hp hd hi hj ij (onB_to hp0 ga) (onB_to hp0 gb) (onB_to hp0 hm))
  have back : ∀ m, onB p P a b m = true → onB p P i j m = true := fun m hm =>
    onB_of hp0 (det_of_line hp hd ha hb (Nat.ne_of_lt hab) (onB_to hp0 (same i gi)) (onB_to hp0 (same j gj))
      (onB_to hp0 hm))

  have big : ∀ m, onB p P i j m = true → m ≠ a → m ≠ b → b < m := by
    intro m hm h1 h2
    cases Nat.lt_or_ge b m with
    | inl h => exact h
    | inr h =>
      have hlt : m < b := Nat.lt_of_le_of_ne h h2
      have h3 := lb m hlt
      have h4 : (onB p P i j m && !Nat.beq m a) = true := by
        rw [hm]
        cases hh : Nat.beq m a with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true hh) h1
      have h5 : (onB p P i j m && !Nat.beq m a) = false := h3
      rw [h4] at h5; exact Bool.noConfusion h5
  have ex3 : ∃ m, m < n ∧ onB p P i j m = true ∧ m ≠ a ∧ m ≠ b := by
    have dec : ∀ x y : Nat, x = y ∨ x ≠ y := fun x y => by
      cases hh : Nat.beq x y with
      | true => exact Or.inl (Nat.eq_of_beq_eq_true hh)
      | false => exact Or.inr (Nat.ne_of_beq_eq_false hh)
    cases dec i a with
    | inl e1 =>
      cases dec j b with
      | inl e2 => exact ⟨k, hk, gk, fun e => ik (e1.trans e.symm), fun e => jk (e2.trans e.symm)⟩
      | inr n2 => exact ⟨j, hj, gj, fun e => ij (e1.trans e.symm), n2⟩
    | inr n1 =>
      cases dec i b with
      | inr n2 => exact ⟨i, hi, gi, n1, n2⟩
      | inl e1 =>
        cases dec j a with
        | inr n3 => exact ⟨j, hj, gj, n3, fun e => ij (e1.trans e.symm)⟩
        | inl e2 => exact ⟨k, hk, gk, fun e => jk (e2.trans e.symm), fun e => ik (e1.trans e.symm)⟩
  obtain ⟨c, hc, gc, c1, c2⟩ := ex3
  have hf : firstB p n P a b = true := by
    have h1 : allN (fun m => Nat.beq m a || !onB p P a b m) b = true := by
      apply allN_of
      intro m hm
      show (Nat.beq m a || !onB p P a b m) = true
      cases hh : Nat.beq m a with
      | true => rfl
      | false =>
        cases ho : onB p P a b m with
        | false => rfl
        | true =>
          have hbm := big m (back m ho) (Nat.ne_of_beq_eq_false hh) (Nat.ne_of_lt hm)
          exact absurd hbm (Nat.not_lt_of_le (Nat.le_of_lt hm))
    have h2 : exN (fun c => Nat.blt b c && onB p P a b c) n = true := by
      apply exN_of hc
      show (Nat.blt b c && onB p P a b c) = true
      rw [same c gc, show Nat.blt b c = true from Nat.ble_eq_true_of_le (big c gc c1 c2)]; rfl
    show (allN (fun m => Nat.beq m a || !onB p P a b m) b && exN (fun c => Nat.blt b c && onB p P a b c) n) = true
    rw [h1, h2]; rfl
  exact ⟨lineAt p n P a b, linesN_mem hb hab hf, filtN_mem hi (same i gi), filtN_mem hj (same j gj),
    filtN_mem hk (same k gk)⟩

theorem onLine_iff {i j k : Nat} (hT : Tri (cfgOf p n P) i j k) :
    OnLine (cfgOf p n P) i j k ↔ (p : Int) ∣ det3Z (P i) (P j) (P k) := by
  constructor
  · intro h; rw [det3Z_eq]; exact cg_zero_iff_r (det_of_onLine hp hd h)
  · intro h; rw [det3Z_eq] at h; exact onLine_of_det hp hd hT (cg_zero_iff_l h)

theorem cfgOf_SRp : SRp p (cfgOf p n P) P := fun _ _ _ hT =>
  ⟨(onLine_iff hp hd hT).1, fun h h' => h ((onLine_iff hp hd hT).2 h')⟩

end

theorem Simple.distinct {p : Nat} (hp : IsPrime p) {C : Cfg} (hs : Simple C) {P : Nat → V3 Int} (hP : SRp p C P) :
    Distinct p C.n P := by
  intro i j hi hj hij he
  obtain ⟨k, hT, hn⟩ := hs i j hi hj hij
  apply (hP i j k hT).2 hn
  rw [det3Z_eq]
  have h := ZC_of_PEqp hp he
  let W := resP p hp
  rw [← det_cyc, ← det_cyc]
  exact cg_zero_iff_r (W.Zadd _ _ (W.Zadd _ _ (W.Zmul _ _ h.1) (W.Zmul _ _ h.2.1)) (W.Zmul _ _ h.2.2))

def simpleB (C : Cfg) : Bool :=
  allN (fun i => allN (fun j => Nat.beq i j || exN (fun k => nonT C i j k) C.n) C.n) C.n

theorem exN_get {g : Nat → Bool} : ∀ {n : Nat}, exN g n = true → ∃ k, k < n ∧ g k = true
  | 0, h => absurd h (fun e => Bool.noConfusion e)
  | n+1, h => by
    cases orT h with
    | inl h1 => exact ⟨n, Nat.lt_succ_self n, h1⟩
    | inr h1 => obtain ⟨k, hk, hg⟩ := exN_get h1; exact ⟨k, Nat.lt_succ_of_lt hk, hg⟩

theorem simpleB_spec {C : Cfg} (h : simpleB C = true) : Simple C := by
  intro i j hi hj hij
  have h1 := allN_spec (allN_spec h i hi) j hj
  cases orT h1 with
  | inl h2 => exact absurd (Nat.eq_of_beq_eq_true h2) hij
  | inr h2 =>
    obtain ⟨k, _, hg⟩ := exN_get h2
    have h3 := andT hg
    have t := trOK_spec h3.1
    exact ⟨k, ⟨t.hi, t.hj, t.hk, t.ij, t.ik, t.jk⟩, not_on_of_false (notT h3.2)⟩

end Radix
