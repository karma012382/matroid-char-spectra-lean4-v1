import Radix.Chain
set_option genInjectivity false
set_option genCtorIdx false
namespace Radix
open LiftP DesignKit

inductive Nm where
  | H
  | V
  | U
  | Z
  | P (i : Nat)
  | Q (i : Nat)
  | M (j : Nat)

def aI (b : Nat → Nat) (j : Nat) : Int := match oddB j with
  | true => (b j : Int)
  | false => -(b j : Int)

def ht (B j : Nat) : Int := match oddB j with
  | true => (B : Int)
  | false => -1

def co (B : Nat) (b : Nat → Nat) : Nm → V3 Int
  | .H => ⟨1, 0, 0⟩
  | .V => ⟨0, 1, 0⟩
  | .U => ⟨1, 1, 0⟩
  | .Z => ⟨0, (B : Int), (B : Int) - 1⟩
  | .P i => ⟨(i : Int), 0, 1⟩
  | .Q i => ⟨(i : Int), 1, 1⟩
  | .M j => ⟨((B : Int) * B - 1) * aI b j, ht B j, (B : Int) - 1⟩

def Nm.ok (B t : Nat) : Nm → Prop
  | .H => True
  | .V => True
  | .U => True
  | .Z => True
  | .P i => i ≤ B
  | .Q i => i ≤ B
  | .M j => j < t

def Nm.idx (B : Nat) : Nm → Nat
  | .H => 0
  | .V => 1
  | .U => 2
  | .Z => 3
  | .P i => i + 4
  | .Q i => (i + (B + 1)) + 4
  | .M j => (j + (2 * B + 2)) + 4

def nmOf (B : Nat) : Nat → Nm
  | 0 => .H
  | 1 => .V
  | 2 => .U
  | 3 => .Z
  | k+4 => match Nat.ble k B with
    | true => .P k
    | false => match Nat.ble k (2 * B + 1) with
      | true => .Q (k - (B + 1))
      | false => .M (k - (2 * B + 2))

def ptB (B : Nat) (b : Nat → Nat) (i : Nat) : V3 Int := co B b (nmOf B i)

def cfgB (p B t : Nat) (b : Nat → Nat) : Cfg := cfgOf p (2 * B + 6 + t) (ptB B b)

def Nm.rk : Nm → Nat
  | .H => 0
  | .V => 1
  | .U => 2
  | .Z => 3
  | .P _ => 4
  | .Q _ => 5
  | .M _ => 6

theorem ble_f {a c : Nat} (h : c < a) : Nat.ble a c = false := bleF h
theorem ble_t {a c : Nat} (h : a ≤ c) : Nat.ble a c = true := Nat.ble_eq_true_of_le h

theorem nm_idx {B t : Nat} : ∀ {x : Nm}, x.ok B t → nmOf B (x.idx B) = x
  | .H, _ => rfl
  | .V, _ => rfl
  | .U, _ => rfl
  | .Z, _ => rfl
  | .P i, h => by
    show (match Nat.ble i B with
      | true => Nm.P i
      | false => match Nat.ble i (2 * B + 1) with
        | true => Nm.Q (i - (B + 1))
        | false => Nm.M (i - (2 * B + 2))) = _
    rw [ble_t h]
  | .Q i, h => by
    have h' : i ≤ B := h
    show (match Nat.ble (i + (B + 1)) B with
      | true => Nm.P (i + (B + 1))
      | false => match Nat.ble (i + (B + 1)) (2 * B + 1) with
        | true => Nm.Q (i + (B + 1) - (B + 1))
        | false => Nm.M (i + (B + 1) - (2 * B + 2))) = _
    rw [ble_f (by lin [i, B] : B < i + (B + 1)), ble_t (by lin [i, B] using h' : i + (B + 1) ≤ 2 * B + 1),
      nadd_sub_cancel]
  | .M j, _ => by
    show (match Nat.ble (j + (2 * B + 2)) B with
      | true => Nm.P (j + (2 * B + 2))
      | false => match Nat.ble (j + (2 * B + 2)) (2 * B + 1) with
        | true => Nm.Q (j + (2 * B + 2) - (B + 1))
        | false => Nm.M (j + (2 * B + 2) - (2 * B + 2))) = _
    rw [ble_f (by lin [j, B] : B < j + (2 * B + 2)), ble_f (by lin [j, B] : 2 * B + 1 < j + (2 * B + 2)),
      nadd_sub_cancel]

theorem idx_lt {B t : Nat} : ∀ {x : Nm}, x.ok B t → x.idx B < 2 * B + 6 + t
  | .H, _ => by show 0 < 2 * B + 6 + t; lin [B, t]
  | .V, _ => by show 1 < 2 * B + 6 + t; lin [B, t]
  | .U, _ => by show 2 < 2 * B + 6 + t; lin [B, t]
  | .Z, _ => by show 3 < 2 * B + 6 + t; lin [B, t]
  | .P i, h => by
    have h' : i ≤ B := h
    show i + 4 < 2 * B + 6 + t; lin [B, t, i] using h'
  | .Q i, h => by
    have h' : i ≤ B := h
    show (i + (B + 1)) + 4 < 2 * B + 6 + t; lin [B, t, i] using h'
  | .M j, h => by
    have h' : j < t := h
    show (j + (2 * B + 2)) + 4 < 2 * B + 6 + t; lin [B, t, j] using h'

theorem nm_ok {B t : Nat} : ∀ {i : Nat}, i < 2 * B + 6 + t → (nmOf B i).ok B t ∧ (nmOf B i).idx B = i
  | 0, _ => ⟨trivial, rfl⟩
  | 1, _ => ⟨trivial, rfl⟩
  | 2, _ => ⟨trivial, rfl⟩
  | 3, _ => ⟨trivial, rfl⟩
  | k+4, h => by
    show Nm.ok B t (match Nat.ble k B with
      | true => Nm.P k
      | false => match Nat.ble k (2 * B + 1) with
        | true => Nm.Q (k - (B + 1))
        | false => Nm.M (k - (2 * B + 2))) ∧ Nm.idx B (match Nat.ble k B with
      | true => Nm.P k
      | false => match Nat.ble k (2 * B + 1) with
        | true => Nm.Q (k - (B + 1))
        | false => Nm.M (k - (2 * B + 2))) = k + 4
    cases h1 : Nat.ble k B with
    | true => exact ⟨Nat.le_of_ble_eq_true h1, rfl⟩
    | false =>
      have g1 : B < k := by
        cases Nat.lt_or_ge B k with
        | inl h => exact h
        | inr h => rw [ble_t h] at h1; exact Bool.noConfusion h1
      cases h2 : Nat.ble k (2 * B + 1) with
      | true =>
        obtain ⟨c, hc⟩ := Nat.le.dest g1
        have hc' : c + (B + 1) = k := by rw [← hc]; exact Nat.add_comm _ _
        have h3 := Nat.le_of_ble_eq_true h2
        rw [← hc'] at h3 ⊢
        rw [nadd_sub_cancel]
        have h4 : c ≤ B := by lin [c, B] using h3
        exact ⟨h4, rfl⟩
      | false =>
        have g2 : 2 * B + 1 < k := by
          cases Nat.lt_or_ge (2 * B + 1) k with
          | inl h => exact h
          | inr h => rw [ble_t h] at h2; exact Bool.noConfusion h2
        obtain ⟨c, hc⟩ := Nat.le.dest g2
        have hc' : c + (2 * B + 2) = k := by rw [← hc]; exact Nat.add_comm _ _
        rw [← hc'] at h ⊢
        rw [nadd_sub_cancel]
        have h4 : c < t := by lin [c, B, t] using h
        exact ⟨h4, rfl⟩

theorem pt_idx {B t : Nat} {b : Nat → Nat} {x : Nm} (h : x.ok B t) : ptB B b (x.idx B) = co B b x := by
  show co B b (nmOf B (x.idx B)) = _
  rw [nm_idx h]

theorem idx_ne {B t : Nat} {x y : Nm} (hx : x.ok B t) (hy : y.ok B t) (h : x ≠ y) : x.idx B ≠ y.idx B := fun e => by
  have := congrArg (nmOf B) e
  rw [nm_idx hx, nm_idx hy] at this
  exact h this

theorem oddB_succ (j : Nat) : oddB (j+1) = !oddB j := rfl

theorem par_gap {i j : Nat} (h : oddB i = oddB j) (hij : i < j) : i + 2 ≤ j := by
  cases Nat.lt_or_ge (i+1) j with
  | inl h' => exact h'
  | inr h' =>
    have e : j = i+1 := Nat.le_antisymm h' hij
    rw [e, oddB_succ] at h
    cases ho : oddB i with
    | true => rw [ho] at h; exact Bool.noConfusion h
    | false => rw [ho] at h; exact Bool.noConfusion h

theorem aI_odd {b : Nat → Nat} {j : Nat} (h : oddB j = true) : aI b j = (b j : Int) := by
  unfold aI; rw [h]
theorem aI_even {b : Nat → Nat} {j : Nat} (h : oddB j = false) : aI b j = -(b j : Int) := by
  unfold aI; rw [h]
theorem ht_odd {B j : Nat} (h : oddB j = true) : ht B j = (B : Int) := by
  unfold ht; rw [h]
theorem ht_even {B j : Nat} (h : oddB j = false) : ht B j = -1 := by
  unfold ht; rw [h]

structure Good (p f t : Nat) (b : Nat → Nat) : Prop where
  hp : IsPrime p
  hf : f + 4 ≤ p
  ch : Ch (f+2) t p b

theorem nat_nz {p m : Nat} (h0 : 0 < m) (hm : m < p) : ¬ Cg p (m : Int) 0 := fun h =>
  Nat.lt_irrefl m (Nat.lt_of_lt_of_le hm (le_of_dvd' h0 (dvd_of_cg h)))

theorem cg_eq0 {p : Nat} {a c : Int} (e : a = c) (h : Cg p a 0) : Cg p c 0 := by rw [← e]; exact h

section
variable {p f t : Nat} {b : Nat → Nat} (g : Good p f t b)
include g

theorem Good.lt_p {m : Nat} (h : m ≤ f + 3) : m < p := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le h) g.hf

theorem Good.nz1 : ¬ Cg p 1 0 := nat_nz (m := 1) (Nat.succ_pos 0) (g.lt_p (Nat.le_add_left 1 (f+2)))
theorem Good.nzB : ¬ Cg p ((f+2 : Nat) : Int) 0 := nat_nz (Nat.succ_pos _) (g.lt_p (Nat.le_succ _))

theorem Good.nzBm : ¬ Cg p (((f+2 : Nat) : Int) - 1) 0 := fun h =>
  nat_nz (m := f+1) (Nat.succ_pos _) (g.lt_p (Nat.le_add_right (f+1) 2)) (cg_eq0
    (ring1 (f : Int) (fun f => (f + 2) - 1) (fun f => f + 1) rfl) h)

theorem Good.nzBB : ¬ Cg p (((f+2 : Nat) : Int) * ((f+2 : Nat) : Int) - 1) 0 := fun h => by
  have e : ((f+2 : Nat) : Int) * ((f+2 : Nat) : Int) - 1 = ((f+1 : Nat) : Int) * ((f+3 : Nat) : Int) :=
    ring1 (f : Int) (fun f => (f + 2) * (f + 2) - 1) (fun f => (f + 1) * (f + 3)) rfl
  cases resP_prime g.hp _ _ (cg_eq0 e h) with
  | inl h => exact nat_nz (m := f+1) (Nat.succ_pos _) (g.lt_p (Nat.le_add_right (f+1) 2)) h
  | inr h => exact nat_nz (m := f+3) (Nat.succ_pos _) (g.lt_p (Nat.le_refl _)) h

theorem Good.neg {a : Int} (h : ¬ Cg p a 0) : ¬ Cg p (-a) 0 := Res.U_neg (resP p g.hp) h
theorem Good.mul {a c : Int} (h : ¬ Cg p a 0) (h' : ¬ Cg p c 0) : ¬ Cg p (a * c) 0 := Res.U_mul (resP p g.hp) h h'

theorem Good.lt_pN : f + 2 < p := g.lt_p (Nat.le_succ _)

theorem Good.b_lt {j : Nat} (hj : j < t) : b j < p := by
  cases j with
  | zero => rw [g.ch.b0]; exact Nat.lt_of_lt_of_le (Nat.succ_pos _) g.hf
  | succ j => exact g.ch.lt_top g.lt_pN (Nat.succ_pos _) hj

theorem Good.two_le : 2 ≤ t := by
  match t, g.ch with
  | 0, h =>
    have e := h.top
    rw [h.b0] at e
    have h1 := g.lt_pN
    rw [← e] at h1; exact absurd h1 (Nat.not_lt_zero _)
  | 1, h =>
    obtain ⟨d, e, hd⟩ := h.ev 0 (Nat.succ_pos 0) rfl
    have e1 : b 1 = p := h.top
    have e2 : b 1 = (f+2) * b 0 + d := e
    rw [h.b0, Nat.mul_zero, Nat.zero_add] at e2
    rw [← e2, e1] at hd
    exact absurd g.lt_pN (Nat.not_lt_of_le hd)
  | t+2, _ => exact Nat.le_add_left 2 t

theorem Good.b_ne {i j : Nat} (hi : i < t) (hj : j < t) (ho : oddB i = oddB j) (hij : i ≠ j) :
    ¬ Cg p ((b j : Int) - (b i : Int)) 0 := by
  have key : ∀ i j, i < j → j < t → oddB i = oddB j → b i < b j := by
    intro i j h hj ho
    have h2 := par_gap ho h
    cases i with
    | zero => rw [g.ch.b0]; exact g.ch.pos j h (Nat.le_of_lt hj)
    | succ i => exact g.ch.lt_far (Nat.succ_pos _) h2 (Nat.le_of_lt hj)
  have ne : b i ≠ b j := by
    cases Nat.lt_or_ge i j with
    | inl h => exact Nat.ne_of_lt (key i j h hj ho)
    | inr h => exact fun e => Nat.ne_of_lt (key j i (Nat.lt_of_le_of_ne h (fun e => hij e.symm)) hi ho.symm) e.symm
  intro h
  obtain ⟨z, hz⟩ := h
  exact ne (cg_eq (g.b_lt hj) (g.b_lt hi) ⟨z, by rw [← hz, zsub0]⟩).symm

theorem Good.i_ne {i j : Nat} (hi : i ≤ f+2) (hj : j ≤ f+2) (hij : i ≠ j) : ¬ Cg p ((j : Int) - (i : Int)) 0 := by
  intro h
  obtain ⟨z, hz⟩ := h
  exact hij (cg_eq (g.lt_p (Nat.le_succ_of_le hj)) (g.lt_p (Nat.le_succ_of_le hi)) ⟨z, by rw [← hz, zsub0]⟩).symm

end

theorem ZC.symm {p : Nat} (hp : IsPrime p) {u v : V3 Int} (h : ZC p u v) : ZC p v u := by
  let W := resP p hp
  have ex : (cross intCR.op v u).x = -(cross intCR.op u v).x :=
    ringR intCR (envV intCR [u, v]) (cross eop (vE 1) (vE 0)).x (eop.neg (cross eop (vE 0) (vE 1)).x) (by decide +kernel)
  have ey : (cross intCR.op v u).y = -(cross intCR.op u v).y :=
    ringR intCR (envV intCR [u, v]) (cross eop (vE 1) (vE 0)).y (eop.neg (cross eop (vE 0) (vE 1)).y) (by decide +kernel)
  have ez : (cross intCR.op v u).z = -(cross intCR.op u v).z :=
    ringR intCR (envV intCR [u, v]) (cross eop (vE 1) (vE 0)).z (eop.neg (cross eop (vE 0) (vE 1)).z) (by decide +kernel)
  exact ⟨W.Zeq ex (W.Zneg h.1), W.Zeq ey (W.Zneg h.2.1), W.Zeq ez (W.Zneg h.2.2)⟩

theorem cH (v : V3 Int) : (crI ⟨1, 0, 0⟩ v).y = -v.z :=
  ringR intCR (envV intCR [v]) (cross eop ⟨1, 0, 0⟩ (vE 0)).y (-(vE 0).z) (by decide +kernel)
theorem cV (v : V3 Int) : (crI ⟨0, 1, 0⟩ v).x = v.z :=
  ringR intCR (envV intCR [v]) (cross eop ⟨0, 1, 0⟩ (vE 0)).x (vE 0).z (by decide +kernel)
theorem cU (v : V3 Int) : (crI ⟨1, 1, 0⟩ v).x = v.z :=
  ringR intCR (envV intCR [v]) (cross eop ⟨1, 1, 0⟩ (vE 0)).x (vE 0).z (by decide +kernel)
theorem cHV : (crI ⟨1, 0, 0⟩ ⟨0, 1, 0⟩).z = 1 := rfl
theorem cHU : (crI ⟨1, 0, 0⟩ ⟨1, 1, 0⟩).z = 1 := rfl
theorem cVU : (crI ⟨0, 1, 0⟩ ⟨1, 1, 0⟩).z = -1 := rfl
theorem cZP (β i : Int) : (crI ⟨0, β, β - 1⟩ ⟨i, 0, 1⟩).x = β :=
  ringR intCR (envR (0 : Int) [β, i]) (cross eop ⟨0, E.v 0, E.v 0 - 1⟩ ⟨E.v 1, 0, 1⟩).x (E.v 0) (by decide +kernel)
theorem cZQ (β i : Int) : (crI ⟨0, β, β - 1⟩ ⟨i, 1, 1⟩).x = 1 :=
  ringR intCR (envR (0 : Int) [β, i]) (cross eop ⟨0, E.v 0, E.v 0 - 1⟩ ⟨E.v 1, 1, 1⟩).x 1 (by decide +kernel)
theorem cZMo (β a : Int) : (crI ⟨0, β, β - 1⟩ ⟨(β * β - 1) * a, β, β - 1⟩).y = ((β - 1) * (β * β - 1)) * a :=
  ringR intCR (envR (0 : Int) [β, a]) (cross eop ⟨0, E.v 0, E.v 0 - 1⟩ ⟨(E.v 0 * E.v 0 - 1) * E.v 1, E.v 0, E.v 0 - 1⟩).y
    (((E.v 0 - 1) * (E.v 0 * E.v 0 - 1)) * E.v 1) (by decide +kernel)
theorem cZMe (β a : Int) : (crI ⟨0, β, β - 1⟩ ⟨(β * β - 1) * a, -1, β - 1⟩).x = β * β - 1 :=
  ringR intCR (envR (0 : Int) [β, a]) (cross eop ⟨0, E.v 0, E.v 0 - 1⟩ ⟨(E.v 0 * E.v 0 - 1) * E.v 1, -1, E.v 0 - 1⟩).x
    (E.v 0 * E.v 0 - 1) (by decide +kernel)
theorem cPP (i j : Int) : (crI ⟨i, 0, 1⟩ ⟨j, 0, 1⟩).y = j - i :=
  ringR intCR (envR (0 : Int) [i, j]) (cross eop ⟨E.v 0, 0, 1⟩ ⟨E.v 1, 0, 1⟩).y (E.v 1 - E.v 0) (by decide +kernel)
theorem cQQ (i j : Int) : (crI ⟨i, 1, 1⟩ ⟨j, 1, 1⟩).y = j - i :=
  ringR intCR (envR (0 : Int) [i, j]) (cross eop ⟨E.v 0, 1, 1⟩ ⟨E.v 1, 1, 1⟩).y (E.v 1 - E.v 0) (by decide +kernel)
theorem cPQ (i j : Int) : (crI ⟨i, 0, 1⟩ ⟨j, 1, 1⟩).x = -1 :=
  ringR intCR (envR (0 : Int) [i, j]) (cross eop ⟨E.v 0, 0, 1⟩ ⟨E.v 1, 1, 1⟩).x (-1) (by decide +kernel)
theorem cPM (i x y z : Int) : (crI ⟨i, 0, 1⟩ ⟨x, y, z⟩).x = -y :=
  ringR intCR (envR (0 : Int) [i, x, y, z]) (cross eop ⟨E.v 0, 0, 1⟩ ⟨E.v 1, E.v 2, E.v 3⟩).x (-E.v 2) (by decide +kernel)
theorem cQM (i x y z : Int) : (crI ⟨i, 1, 1⟩ ⟨x, y, z⟩).x = z - y :=
  ringR intCR (envR (0 : Int) [i, x, y, z]) (cross eop ⟨E.v 0, 1, 1⟩ ⟨E.v 1, E.v 2, E.v 3⟩).x (E.v 3 - E.v 2) (by decide +kernel)
theorem cMM (β a c h h' : Int) : (crI ⟨(β * β - 1) * a, h, β - 1⟩ ⟨(β * β - 1) * c, h', β - 1⟩).y
    = ((β - 1) * (β * β - 1)) * (c - a) :=
  ringR intCR (envR (0 : Int) [β, a, c, h, h'])
    (cross eop ⟨(E.v 0 * E.v 0 - 1) * E.v 1, E.v 3, E.v 0 - 1⟩ ⟨(E.v 0 * E.v 0 - 1) * E.v 2, E.v 4, E.v 0 - 1⟩).y
    (((E.v 0 - 1) * (E.v 0 * E.v 0 - 1)) * (E.v 2 - E.v 1)) (by decide +kernel)
theorem cMMh (β x y : Int) : (crI ⟨x, β, β - 1⟩ ⟨y, -1, β - 1⟩).x = β * β - 1 :=
  ringR intCR (envR (0 : Int) [β, x, y]) (cross eop ⟨E.v 1, E.v 0, E.v 0 - 1⟩ ⟨E.v 2, -1, E.v 0 - 1⟩).x
    (E.v 0 * E.v 0 - 1) (by decide +kernel)

section
variable {p f t : Nat} {b : Nat → Nat} (g : Good p f t b)
include g

theorem Good.ZM {j : Nat} (hj : j < t) : ¬ ZC p (co (f+2) b .Z) (co (f+2) b (.M j)) := by
  cases ho : oddB j with
  | true =>
    intro h
    have h2 := h.2.1
    have e : (crI (co (f+2) b .Z) (co (f+2) b (.M j))).y = ((((f+2 : Nat) : Int) - 1) *
        (((f+2 : Nat) : Int) * ((f+2 : Nat) : Int) - 1)) * (b j : Int) := by
      show (crI ⟨0, ((f+2 : Nat) : Int), ((f+2 : Nat) : Int) - 1⟩ ⟨_ * aI b j, ht (f+2) j, _⟩).y = _
      rw [ht_odd ho, aI_odd ho]; exact cZMo _ _
    have h0 : 0 < j := by
      cases j with
      | zero => exact Bool.noConfusion ho
      | succ j => exact Nat.succ_pos j
    exact g.mul (g.mul g.nzBm g.nzBB) (nat_nz (g.ch.pos j h0 (Nat.le_of_lt hj)) (g.b_lt hj)) (cg_eq0 e h2)
  | false =>
    intro h
    have e : (crI (co (f+2) b .Z) (co (f+2) b (.M j))).x =
        ((f+2 : Nat) : Int) * ((f+2 : Nat) : Int) - 1 := by
      show (crI ⟨0, ((f+2 : Nat) : Int), ((f+2 : Nat) : Int) - 1⟩ ⟨_ * aI b j, ht (f+2) j, _⟩).x = _
      rw [ht_even ho]; exact cZMe _ _
    exact g.nzBB (cg_eq0 e h.1)

theorem Good.PM {i j : Nat} : ¬ ZC p (co (f+2) b (.P i)) (co (f+2) b (.M j)) := by
  intro h
  have h1 : Cg p (-(ht (f+2) j)) 0 := cg_eq0 (cPM _ _ _ _) h.1
  cases ho : oddB j with
  | true => rw [ht_odd ho] at h1; exact g.neg g.nzB h1
  | false => rw [ht_even ho] at h1; exact g.nz1 h1

theorem Good.QM {i j : Nat} : ¬ ZC p (co (f+2) b (.Q i)) (co (f+2) b (.M j)) := by
  intro h
  have h1 : Cg p ((((f+2 : Nat) : Int) - 1) - (ht (f+2) j)) 0 := cg_eq0 (cQM _ _ _ _) h.1
  cases ho : oddB j with
  | true =>
    rw [ht_odd ho] at h1
    exact g.neg g.nz1 (cg_eq0 (ring1 ((f+2 : Nat) : Int) (fun β => β - 1 - β) (fun _ => -1) rfl) h1)
  | false =>
    rw [ht_even ho] at h1
    exact g.nzB (cg_eq0 (ring1 ((f+2 : Nat) : Int) (fun β => β - 1 - -1) (fun β => β) rfl) h1)

theorem Good.MM {i j : Nat} (hi : i < t) (hj : j < t) (hij : i ≠ j) :
    ¬ ZC p (co (f+2) b (.M i)) (co (f+2) b (.M j)) := by
  have hy : ∀ a c : Int, aI b i = a → aI b j = c → ¬ Cg p (c - a) 0 →
      ¬ ZC p (co (f+2) b (.M i)) (co (f+2) b (.M j)) := by
    intro a c ea ec hn h
    have h1 : Cg p ((((f+2 : Nat) : Int) - 1) * (((f+2 : Nat) : Int) * ((f+2 : Nat) : Int) - 1) *
        (aI b j - aI b i)) 0 := cg_eq0 (cMM _ _ _ _ _) h.2.1
    rw [ea, ec] at h1
    exact g.mul (g.mul g.nzBm g.nzBB) hn h1
  cases ho : oddB i with
  | true =>
    cases ho' : oddB j with
    | true =>
      exact hy _ _ (aI_odd ho) (aI_odd ho') (g.b_ne hi hj (ho.trans ho'.symm) hij)
    | false =>
      intro h
      have e : (crI (co (f+2) b (.M i)) (co (f+2) b (.M j))).x = ((f+2 : Nat) : Int) * ((f+2 : Nat) : Int) - 1 := by
        show (crI ⟨_, ht (f+2) i, _⟩ ⟨_, ht (f+2) j, _⟩).x = _
        rw [ht_odd ho, ht_even ho']; exact cMMh _ _ _
      exact g.nzBB (cg_eq0 e h.1)
  | false =>
    cases ho' : oddB j with
    | false =>
      refine hy _ _ (aI_even ho) (aI_even ho') (fun h => ?_)
      have h1 : Cg p (-((b j : Int) - (b i : Int))) 0 := cg_eq0
        (ring2 (b i : Int) (b j : Int) (fun x y => -y - -x) (fun x y => -(y - x)) rfl) h
      exact g.neg (g.b_ne hi hj (ho.trans ho'.symm) hij) h1
    | true =>
      intro h
      have h' := ZC.symm g.hp h
      have e : (crI (co (f+2) b (.M j)) (co (f+2) b (.M i))).x = ((f+2 : Nat) : Int) * ((f+2 : Nat) : Int) - 1 := by
        show (crI ⟨_, ht (f+2) j, _⟩ ⟨_, ht (f+2) i, _⟩).x = _
        rw [ht_odd ho', ht_even ho]; exact cMMh _ _ _
      exact g.nzBB (cg_eq0 e h'.1)

theorem Good.fz : ∀ {x : Nm}, 3 ≤ x.rk → ¬ Cg p (co (f+2) b x).z 0
  | .H, h => absurd h (by decide)
  | .V, h => absurd h (by decide)
  | .U, h => absurd h (by decide)
  | .Z, _ => g.nzBm
  | .P _, _ => g.nz1
  | .Q _, _ => g.nz1
  | .M _, _ => g.nzBm

theorem Good.infH {x : Nm} (h : 3 ≤ x.rk) : ¬ ZC p (co (f+2) b .H) (co (f+2) b x) := fun hz =>
  g.neg (g.fz h) (cg_eq0 (cH _) hz.2.1)
theorem Good.infV {x : Nm} (h : 3 ≤ x.rk) : ¬ ZC p (co (f+2) b .V) (co (f+2) b x) := fun hz =>
  g.fz h (cg_eq0 (cV _) hz.1)
theorem Good.infU {x : Nm} (h : 3 ≤ x.rk) : ¬ ZC p (co (f+2) b .U) (co (f+2) b x) := fun hz =>
  g.fz h (cg_eq0 (cU _) hz.1)

theorem Good.co_ne {x y : Nm} (hx : x.ok (f+2) t) (hy : y.ok (f+2) t) (hne : x ≠ y) :
    ¬ ZC p (co (f+2) b x) (co (f+2) b y) := by
  cases x with
  | H =>
    cases y with
    | H => exact absurd rfl hne
    | V => exact fun h => g.nz1 (cg_eq0 cHV h.2.2)
    | U => exact fun h => g.nz1 (cg_eq0 cHU h.2.2)
    | Z => exact g.infH (by show 3 ≤ 3; decide)
    | P j => exact g.infH (by show 3 ≤ 4; decide)
    | Q j => exact g.infH (by show 3 ≤ 5; decide)
    | M j => exact g.infH (by show 3 ≤ 6; decide)
  | V =>
    cases y with
    | H => exact fun h' => (fun h => g.nz1 (cg_eq0 cHV h.2.2) : ¬ ZC p (co (f+2) b .H) (co (f+2) b .V)) (ZC.symm g.hp h')
    | V => exact absurd rfl hne
    | U => exact fun h => g.neg g.nz1 (cg_eq0 cVU h.2.2)
    | Z => exact g.infV (by show 3 ≤ 3; decide)
    | P j => exact g.infV (by show 3 ≤ 4; decide)
    | Q j => exact g.infV (by show 3 ≤ 5; decide)
    | M j => exact g.infV (by show 3 ≤ 6; decide)
  | U =>
    cases y with
    | H => exact fun h' => (fun h => g.nz1 (cg_eq0 cHU h.2.2) : ¬ ZC p (co (f+2) b .H) (co (f+2) b .U)) (ZC.symm g.hp h')
    | V => exact fun h' => (fun h => g.neg g.nz1 (cg_eq0 cVU h.2.2) : ¬ ZC p (co (f+2) b .V) (co (f+2) b .U)) (ZC.symm g.hp h')
    | U => exact absurd rfl hne
    | Z => exact g.infU (by show 3 ≤ 3; decide)
    | P j => exact g.infU (by show 3 ≤ 4; decide)
    | Q j => exact g.infU (by show 3 ≤ 5; decide)
    | M j => exact g.infU (by show 3 ≤ 6; decide)
  | Z =>
    cases y with
    | H => exact fun h' => (g.infH (by show 3 ≤ 3; decide) : ¬ ZC p (co (f+2) b .H) (co (f+2) b .Z)) (ZC.symm g.hp h')
    | V => exact fun h' => (g.infV (by show 3 ≤ 3; decide) : ¬ ZC p (co (f+2) b .V) (co (f+2) b .Z)) (ZC.symm g.hp h')
    | U => exact fun h' => (g.infU (by show 3 ≤ 3; decide) : ¬ ZC p (co (f+2) b .U) (co (f+2) b .Z)) (ZC.symm g.hp h')
    | Z => exact absurd rfl hne
    | P j => exact fun h => g.nzB (cg_eq0 (cZP _ _) h.1)
    | Q j => exact fun h => g.nz1 (cg_eq0 (cZQ _ _) h.1)
    | M j => exact g.ZM hy
  | P i =>
    cases y with
    | H => exact fun h' => (g.infH (by show 3 ≤ 4; decide) : ¬ ZC p (co (f+2) b .H) (co (f+2) b (.P i))) (ZC.symm g.hp h')
    | V => exact fun h' => (g.infV (by show 3 ≤ 4; decide) : ¬ ZC p (co (f+2) b .V) (co (f+2) b (.P i))) (ZC.symm g.hp h')
    | U => exact fun h' => (g.infU (by show 3 ≤ 4; decide) : ¬ ZC p (co (f+2) b .U) (co (f+2) b (.P i))) (ZC.symm g.hp h')
    | Z => exact fun h' => (fun h => g.nzB (cg_eq0 (cZP _ _) h.1) : ¬ ZC p (co (f+2) b .Z) (co (f+2) b (.P i))) (ZC.symm g.hp h')
    | P j => exact fun h => g.i_ne hx hy (fun e => hne (congrArg Nm.P e)) (cg_eq0 (cPP _ _) h.2.1)
    | Q j => exact fun h => g.neg g.nz1 (cg_eq0 (cPQ _ _) h.1)
    | M j => exact g.PM
  | Q i =>
    cases y with
    | H => exact fun h' => (g.infH (by show 3 ≤ 5; decide) : ¬ ZC p (co (f+2) b .H) (co (f+2) b (.Q i))) (ZC.symm g.hp h')
    | V => exact fun h' => (g.infV (by show 3 ≤ 5; decide) : ¬ ZC p (co (f+2) b .V) (co (f+2) b (.Q i))) (ZC.symm g.hp h')
    | U => exact fun h' => (g.infU (by show 3 ≤ 5; decide) : ¬ ZC p (co (f+2) b .U) (co (f+2) b (.Q i))) (ZC.symm g.hp h')
    | Z => exact fun h' => (fun h => g.nz1 (cg_eq0 (cZQ _ _) h.1) : ¬ ZC p (co (f+2) b .Z) (co (f+2) b (.Q i))) (ZC.symm g.hp h')
    | P j => exact fun h' => (fun h => g.neg g.nz1 (cg_eq0 (cPQ _ _) h.1) : ¬ ZC p (co (f+2) b (.P j)) (co (f+2) b (.Q i))) (ZC.symm g.hp h')
    | Q j => exact fun h => g.i_ne hx hy (fun e => hne (congrArg Nm.Q e)) (cg_eq0 (cQQ _ _) h.2.1)
    | M j => exact g.QM
  | M i =>
    cases y with
    | H => exact fun h' => (g.infH (by show 3 ≤ 6; decide) : ¬ ZC p (co (f+2) b .H) (co (f+2) b (.M i))) (ZC.symm g.hp h')
    | V => exact fun h' => (g.infV (by show 3 ≤ 6; decide) : ¬ ZC p (co (f+2) b .V) (co (f+2) b (.M i))) (ZC.symm g.hp h')
    | U => exact fun h' => (g.infU (by show 3 ≤ 6; decide) : ¬ ZC p (co (f+2) b .U) (co (f+2) b (.M i))) (ZC.symm g.hp h')
    | Z => exact fun h' => (g.ZM hx : ¬ ZC p (co (f+2) b .Z) (co (f+2) b (.M i))) (ZC.symm g.hp h')
    | P j => exact fun h' => (g.PM : ¬ ZC p (co (f+2) b (.P j)) (co (f+2) b (.M i))) (ZC.symm g.hp h')
    | Q j => exact fun h' => (g.QM : ¬ ZC p (co (f+2) b (.Q j)) (co (f+2) b (.M i))) (ZC.symm g.hp h')
    | M j => exact g.MM hx hy (fun e => hne (congrArg Nm.M e))
end
end Radix
