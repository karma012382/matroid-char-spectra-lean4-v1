import Radix.Step
set_option genInjectivity false
set_option genCtorIdx false
namespace Radix
open LiftP DesignKit

theorem ne_rk {x y : Nm} (h : Nat.beq x.rk y.rk = false) : x ≠ y := fun e => by
  rw [e, nbeq_refl] at h; exact Bool.noConfusion h

def Nm.no : Nm → Nat
  | .H => 0
  | .V => 0
  | .U => 0
  | .Z => 0
  | .P i => i
  | .Q i => i
  | .M j => j

theorem ne_no {x y : Nm} (h : x.no ≠ y.no) : x ≠ y := fun e => h (congrArg Nm.no e)

theorem nzd {p : Nat} {a c : Int} (e : a = c) (h : ¬ Cg p c 0) : ¬ Cg p a 0 := fun h' => h (cg_eq0 e h')

def xH : V3 E := ⟨1, 0, 0⟩
def xV : V3 E := ⟨0, 1, 0⟩
def xU : V3 E := ⟨1, 1, 0⟩
def xZ : V3 E := ⟨0, E.v 0, E.v 0 - 1⟩
def xP (i : E) : V3 E := ⟨i, 0, 1⟩
def xQ (i : E) : V3 E := ⟨i, 1, 1⟩
def xMe (a : E) : V3 E := ⟨(E.v 0 * E.v 0 - 1) * a, -1, E.v 0 - 1⟩
def xMo (a : E) : V3 E := ⟨(E.v 0 * E.v 0 - 1) * a, E.v 0, E.v 0 - 1⟩
def d3 (u v w : V3 E) : E := det3 eop u v w
def cc4 (a b c d : V3 E) : V3 E := cross eop (cross eop a b) (cross eop c d)

def nx (a d : E) : E := -E.v 0 * a + d

theorem co_Me {B j : Nat} {b : Nat → Nat} (ho : oddB j = false) :
    co B b (.M j) = ⟨((B : Int) * B - 1) * aI b j, -1, (B : Int) - 1⟩ := by
  show (⟨_, ht B j, _⟩ : V3 Int) = _; rw [ht_even ho]
theorem co_Mo {B j : Nat} {b : Nat → Nat} (ho : oddB j = true) :
    co B b (.M j) = ⟨((B : Int) * B - 1) * aI b j, (B : Int), (B : Int) - 1⟩ := by
  show (⟨_, ht B j, _⟩ : V3 Int) = _; rw [ht_odd ho]

section
variable {p f t : Nat} {b : Nat → Nat} (g : Good p f t b)
include g

theorem Good.aI_succ {j : Nat} (hj : j < t) :
    ∃ d : Nat, d ≤ f+2 ∧ aI b (j+1) = -((f+2 : Nat) : Int) * aI b j + (d : Int) := by
  cases ho : oddB j with
  | false =>
    obtain ⟨d, e, hd⟩ := g.ch.ev j hj ho
    have ho' : oddB (j+1) = true := by show (!oddB j) = true; rw [ho]; rfl
    refine ⟨d, hd, ?_⟩
    rw [aI_even ho, aI_odd ho', e]
    show ((f+2 : Nat) : Int) * (b j : Int) + (d : Int) = _
    exact ring3 ((f+2 : Nat) : Int) (b j : Int) (d : Int) (fun β x d => β * x + d) (fun β x d => -β * -x + d) rfl
  | true =>
    obtain ⟨d, e, hd⟩ := g.ch.od j hj ho
    have ho' : oddB (j+1) = false := by show (!oddB j) = false; rw [ho]; rfl
    refine ⟨d, Nat.le_of_lt hd, ?_⟩
    rw [aI_odd ho, aI_even ho']
    have e' : (b (j+1) : Int) + (d : Int) = ((f+2 : Nat) : Int) * (b j : Int) := congrArg Int.ofNat e
    exact lc1 e' (-1) (ring4 ((f+2 : Nat) : Int) (b j : Int) (d : Int) (b (j+1) : Int)
      (fun β x d y => -y - (-β * x + d)) (fun β x d y => (-1) * (y + d - β * x)) rfl)

theorem Good.aI0 : aI b 0 = 0 := by
  show -(b 0 : Int) = 0
  rw [g.ch.b0]; rfl

theorem Good.tpos : 0 < t := Nat.lt_of_lt_of_le (Nat.succ_pos 1) g.two_le

theorem Good.co_M0 : co (f+2) b (.M 0) = ⟨(((f+2 : Nat) : Int) * ((f+2 : Nat) : Int) - 1) * 0, -1, ((f+2 : Nat) : Int) - 1⟩ := by
  rw [co_Me rfl, g.aI0]

theorem Good.nzBBn : ¬ Cg p (1 - ((f+2 : Nat) : Int) * ((f+2 : Nat) : Int)) 0 :=
  nzd (ring1 ((f+2 : Nat) : Int) (fun β => 1 - β * β) (fun β => -(β * β - 1)) rfl) (g.neg g.nzBB)

end

section
variable {p f t : Nat} {b : Nat → Nat} (g : Good p f t b)
variable {R : Type} {S : CR R} (W : Res S) {P : Nat → V3 R} (hP : SRW W (cfgB p (f+2) t b) P)
variable (fH : Fix W (f+2) b P .H) (fV : Fix W (f+2) b P .V) (fP0 : Fix W (f+2) b P (.P 0)) (fQ1 : Fix W (f+2) b P (.Q 1))
include g hP fH fV fP0 fQ1

theorem Good.fU : Fix W (f+2) b P .U :=
  g.step W hP (a := .H) (b' := .V) (c := .P 0) (d := .Q 1) (e := .H) trivial trivial (Nat.zero_le _)
    (Nat.le_add_left 1 (f+1)) trivial trivial fH fV fP0 fQ1 fH
    (ne_rk rfl) (ne_rk rfl) (ne_rk rfl) (ne_rk rfl) (ne_rk rfl) (ne_rk rfl)
    (g.neg g.nz1) g.nz1 (.inl g.nz1) rfl rfl (-1) rfl

theorem Good.fQ0 : Fix W (f+2) b P (.Q 0) :=
  g.step W hP (a := .H) (b' := .Q 1) (c := .V) (d := .P 0) (e := .H) trivial (Nat.le_add_left 1 (f+1)) trivial
    (Nat.zero_le _) trivial (Nat.zero_le _) fH fQ1 fV fP0 fH
    (ne_rk rfl) (ne_rk rfl) (ne_no (by decide)) (ne_rk rfl) (ne_rk rfl) (ne_rk rfl)
    g.nz1 (g.neg g.nz1) (.inl g.nz1) rfl rfl 1 rfl

theorem Good.fPQ : ∀ i, i ≤ f+2 → Fix W (f+2) b P (.P i) ∧ Fix W (f+2) b P (.Q i)
  | 0, _ => ⟨fP0, g.fQ0 W hP fH fV fP0 fQ1⟩
  | i+1, hi => by
    have hi' : i ≤ f+2 := Nat.le_of_succ_le hi
    obtain ⟨hp, _⟩ := Good.fPQ i hi'
    have hq0 := g.fQ0 W hP fH fV fP0 fQ1
    have hu := g.fU W hP fH fV fP0 fQ1
    let ρ := envR (0 : Int) [((f+2 : Nat) : Int), (i : Int)]
    have hq : Fix W (f+2) b P (.Q (i+1)) :=
      g.step W hP (a := .H) (b' := .Q 0) (c := .U) (d := .P i) (e := .H) trivial (Nat.zero_le _) trivial
        hi' trivial hi fH hq0 hu hp fH
        (ne_rk rfl) (ne_rk rfl) (ne_no (fun e => Nat.noConfusion e)) (ne_rk rfl) (ne_rk rfl) (ne_rk rfl)
        (nzd (ringR intCR ρ (d3 xU (xP (E.v 1)) xH) 1 (by decide +kernel)) g.nz1)
        (nzd (ringR intCR ρ (d3 (xQ (E.v 1 + 1)) xU xH) (-1) (by decide +kernel)) (g.neg g.nz1))
        (.inl (nzd (ringR intCR ρ (d3 xH (xQ 0) (xP (E.v 1))) 1 (by decide +kernel)) g.nz1))
        (ringR intCR ρ (d3 xH (xQ 0) (xQ (E.v 1 + 1))) 0 (by decide +kernel))
        (ringR intCR ρ (d3 xU (xP (E.v 1)) (xQ (E.v 1 + 1))) 0 (by decide +kernel)) 1
        (ringV intCR ρ (cc4 xH (xQ 0) xU (xP (E.v 1))) (smul eop 1 (xQ (E.v 1 + 1))) (by decide +kernel))
    refine ⟨?_, hq⟩
    exact g.step W hP (a := .V) (b' := .Q (i+1)) (c := .H) (d := .P 0) (e := .V) trivial hi trivial
        (Nat.zero_le _) trivial hi fV hq fH fP0 fV
        (ne_rk rfl) (ne_rk rfl) (ne_rk rfl) (ne_rk rfl) (ne_rk rfl) (ne_no (fun e => Nat.noConfusion e))
        (g.neg g.nz1)
        (nzd (ringR intCR ρ (d3 (xP (E.v 1 + 1)) xH xV) 1 (by decide +kernel)) g.nz1)
        (.inr (nzd (ringR intCR ρ (d3 xV (xQ (E.v 1 + 1)) xH) 1 (by decide +kernel)) g.nz1))
        (ringR intCR ρ (d3 xV (xQ (E.v 1 + 1)) (xP (E.v 1 + 1))) 0 (by decide +kernel))
        (ringR intCR ρ (d3 xH (xP 0) (xP (E.v 1 + 1))) 0 (by decide +kernel)) (-1)
        (ringV intCR ρ (cc4 xV (xQ (E.v 1 + 1)) xH (xP 0)) (smul eop (-1) (xP (E.v 1 + 1))) (by decide +kernel))

theorem Good.fM0 : Fix W (f+2) b P (.M 0) := by
  have h1 := (g.fPQ W hP fH fV fP0 fQ1 1 (Nat.le_add_left 1 (f+1))).1
  have h2 := (g.fPQ W hP fH fV fP0 fQ1 (f+2) (Nat.le_refl _)).2
  let ρ := envR (0 : Int) [((f+2 : Nat) : Int)]
  refine g.step W hP (a := .V) (b' := .P 0) (c := .P 1) (d := .Q (f+2)) (e := .V) trivial (Nat.zero_le _)
    (Nat.le_add_left 1 (f+1)) (Nat.le_refl _) trivial g.tpos fV fP0 h1 h2 fV
    (ne_rk rfl) (ne_rk rfl) (ne_rk rfl) (ne_rk rfl) (ne_rk rfl) (ne_rk rfl) ?_ ?_ (.inr ?_) ?_ ?_ 1 ?_
  · exact nzd (ringR intCR ρ (d3 (xP 1) (xQ (E.v 0)) xV) (E.v 0 - 1) (by decide +kernel)) g.nzBm
  · rw [g.co_M0]
    exact nzd (ringR intCR ρ (d3 (xMe 0) (xP 1) xV) (E.v 0 - 1) (by decide +kernel)) g.nzBm
  · exact g.nz1
  · rw [g.co_M0]
    exact ringR intCR ρ (d3 xV (xP 0) (xMe 0)) 0 (by decide +kernel)
  · rw [g.co_M0]
    exact ringR intCR ρ (d3 (xP 1) (xQ (E.v 0)) (xMe 0)) 0 (by decide +kernel)
  · rw [g.co_M0]
    exact ringV intCR ρ (cc4 xV (xP 0) (xP 1) (xQ (E.v 0))) (smul eop 1 (xMe 0)) (by decide +kernel)

theorem Good.fZ : Fix W (f+2) b P .Z := by
  have h1 := fQ1
  have h2 := (g.fPQ W hP fH fV fP0 fQ1 (f+2) (Nat.le_refl _)).1
  let ρ := envR (0 : Int) [((f+2 : Nat) : Int)]
  refine g.step W hP (a := .V) (b' := .P 0) (c := .Q 1) (d := .P (f+2)) (e := .V) trivial (Nat.zero_le _)
    (Nat.le_add_left 1 (f+1)) (Nat.le_refl _) trivial trivial fV fP0 h1 h2 fV
    (ne_rk rfl) (ne_rk rfl) (ne_rk rfl) (ne_rk rfl) (ne_rk rfl) (ne_rk rfl) ?_ ?_ (.inr ?_) ?_ ?_ 1 ?_
  · exact nzd (ringR intCR ρ (d3 (xQ 1) (xP (E.v 0)) xV) (E.v 0 - 1) (by decide +kernel)) g.nzBm
  · exact nzd (ringR intCR ρ (d3 xZ (xQ 1) xV) (E.v 0 - 1) (by decide +kernel)) g.nzBm
  · exact g.nz1
  · exact ringR intCR ρ (d3 xV (xP 0) xZ) 0 (by decide +kernel)
  · exact ringR intCR ρ (d3 (xQ 1) (xP (E.v 0)) xZ) 0 (by decide +kernel)
  · exact ringV intCR ρ (cc4 xV (xP 0) (xQ 1) (xP (E.v 0))) (smul eop 1 xZ) (by decide +kernel)

theorem Good.fM : ∀ j, j < t → Fix W (f+2) b P (.M j)
  | 0, _ => g.fM0 W hP fH fV fP0 fQ1
  | j+1, hj => by
    have hj' : j < t := Nat.lt_of_succ_lt hj
    have ih := Good.fM j hj'
    obtain ⟨d, hd, e⟩ := g.aI_succ hj'
    have hPd := (g.fPQ W hP fH fV fP0 fQ1 d hd).1
    have hQd := (g.fPQ W hP fH fV fP0 fQ1 d hd).2
    let ρ := envR (0 : Int) [((f+2 : Nat) : Int), aI b j, (d : Int)]
    cases ho : oddB j with
    | false =>
      have ho' : oddB (j+1) = true := by show (!oddB j) = true; rw [ho]; rfl
      refine g.step W hP (a := .H) (b' := .Z) (c := .M j) (d := .P d) (e := .H) trivial trivial
        hj' hd trivial hj fH (g.fZ W hP fH fV fP0 fQ1) ih hPd fH
        (ne_rk rfl) (ne_rk rfl) (ne_rk rfl) (ne_rk rfl) (ne_no (Nat.ne_of_lt (Nat.lt_succ_self j))) (ne_rk rfl)
        ?_ ?_ (.inl ?_) ?_ ?_ (-1) ?_
      · rw [co_Me ho]
        exact nzd (ringR intCR ρ (d3 (xMe (E.v 1)) (xP (E.v 2)) xH) (-1) (by decide +kernel)) (g.neg g.nz1)
      · rw [co_Me ho, co_Mo ho', e]
        exact nzd (ringR intCR ρ (d3 (xMo (nx (E.v 1) (E.v 2))) (xMe (E.v 1)) xH) (E.v 0 * E.v 0 - 1) (by decide +kernel)) g.nzBB
      · exact nzd (ringR intCR ρ (d3 xH xZ (xP (E.v 2))) (E.v 0) (by decide +kernel)) g.nzB
      · rw [co_Mo ho', e]
        exact ringR intCR ρ (d3 xH xZ (xMo (nx (E.v 1) (E.v 2)))) 0 (by decide +kernel)
      · rw [co_Me ho, co_Mo ho', e]
        exact ringR intCR ρ (d3 (xMe (E.v 1)) (xP (E.v 2)) (xMo (nx (E.v 1) (E.v 2)))) 0 (by decide +kernel)
      · rw [co_Me ho, co_Mo ho', e]
        exact ringV intCR ρ (cc4 xH xZ (xMe (E.v 1)) (xP (E.v 2))) (smul eop (-1) (xMo (nx (E.v 1) (E.v 2)))) (by decide +kernel)
    | true =>
      have ho' : oddB (j+1) = false := by show (!oddB j) = false; rw [ho]; rfl
      refine g.step W hP (a := .H) (b' := .M 0) (c := .M j) (d := .Q d) (e := .H) trivial g.tpos
        hj' hd trivial hj fH (g.fM0 W hP fH fV fP0 fQ1) ih hQd fH
        (ne_rk rfl) (ne_rk rfl) (ne_no (fun e => Nat.noConfusion e)) (ne_rk rfl)
        (ne_no (Nat.ne_of_lt (Nat.lt_succ_self j))) (ne_rk rfl)
        ?_ ?_ (.inl ?_) ?_ ?_ 1 ?_
      · rw [co_Mo ho]
        exact nzd (ringR intCR ρ (d3 (xMo (E.v 1)) (xQ (E.v 2)) xH) 1 (by decide +kernel)) g.nz1
      · rw [co_Mo ho, co_Me ho', e]
        exact nzd (ringR intCR ρ (d3 (xMe (nx (E.v 1) (E.v 2))) (xMo (E.v 1)) xH) (1 - E.v 0 * E.v 0) (by decide +kernel)) g.nzBBn
      · rw [g.co_M0]
        exact nzd (ringR intCR ρ (d3 xH (xMe 0) (xQ (E.v 2))) (-E.v 0) (by decide +kernel)) (g.neg g.nzB)
      · rw [g.co_M0, co_Me ho', e]
        exact ringR intCR ρ (d3 xH (xMe 0) (xMe (nx (E.v 1) (E.v 2)))) 0 (by decide +kernel)
      · rw [co_Mo ho, co_Me ho', e]
        exact ringR intCR ρ (d3 (xMo (E.v 1)) (xQ (E.v 2)) (xMe (nx (E.v 1) (E.v 2)))) 0 (by decide +kernel)
      · rw [g.co_M0, co_Mo ho, co_Me ho', e]
        exact ringV intCR ρ (cc4 xH (xMe 0) (xMo (E.v 1)) (xQ (E.v 2))) (smul eop 1 (xMe (nx (E.v 1) (E.v 2)))) (by decide +kernel)
end
end Radix
