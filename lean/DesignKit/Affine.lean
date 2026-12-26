import DesignKit.Projective
set_option genInjectivity false
set_option genCtorIdx false
namespace DesignKit

def Disj (A : Nat → Nat → Bool) (v l m : Nat) : Prop :=
  ∀ q, q < v → ¬ (A q l = true ∧ A q m = true)

structure AffPlane (A : Nat → Nat → Bool) (v b : Nat) : Prop where

  join : ∀ p q, p < v → q < v → p ≠ q →
    ∃ l, l < b ∧ (A p l = true ∧ A q l = true) ∧
      ∀ m, m < b → A p m = true → A q m = true → m = l

  par : ∀ l p, l < b → p < v → A p l = false →
    ∃ m, m < b ∧ (A p m = true ∧ Disj A v l m) ∧
      ∀ k, k < b → A p k = true → Disj A v l k → k = m

  tri : ∃ x y z, (x < v ∧ y < v ∧ z < v) ∧ (x ≠ y ∧ x ≠ z ∧ y ≠ z) ∧ NonCollinear A b x y z

theorem AffPlane.joint_one {A : Nat → Nat → Bool} {v b : Nat} (h : AffPlane A v b)
    {p q : Nat} (hp : p < v) (hq : q < v) (hne : p ≠ q) : joint A b p q = 1 :=
  joint_eq_one_iff.2 (h.join p q hp hq hne)

theorem disj_iff {A : Nat → Nat → Bool} {v l m : Nat} : Disj A v l m ↔ meet A v l m = 0 := by
  constructor
  · intro h
    apply cnt_eq_zero
    intro q hq
    cases e : (A q l && A q m) with
    | false => rfl
    | true => exact absurd ⟨band_left e, band_right e⟩ (h q hq)
  · intro h q hq ⟨h1, h2⟩
    have h3 : (A q l && A q m) = false := all_false_of_cnt_zero h q hq
    rw [band_intro h1 h2] at h3; exact nomatch h3

theorem Disj.symm {A : Nat → Nat → Bool} {v l m : Nat} (h : Disj A v l m) : Disj A v m l :=
  fun q hq ⟨h1, h2⟩ => h q hq ⟨h2, h1⟩

theorem meet_zero_or_one {A : Nat → Nat → Bool} {v b l m : Nat}
    (hj : ∀ p q, p < v → q < v → p ≠ q → joint A b p q = 1)
    (hl : l < b) (hm : m < b) (hne : l ≠ m) : meet A v l m = 0 ∨ meet A v l m = 1 := by
  cases Nat.lt_or_ge (meet A v l m) 2 with
  | inl h =>
    cases Nat.lt_succ_iff_lt_or_eq.1 h with
    | inl h' => exact Or.inl (Nat.le_antisymm (Nat.le_of_lt_succ h') (Nat.zero_le _))
    | inr h' => exact Or.inr h'
  | inr h =>
    exfalso
    obtain ⟨p, hp, fp, _⟩ := exists_avoid1 h 0
    obtain ⟨q, hq, fq, qp⟩ := exists_avoid1 h p
    exact hne (line_unique (hj q p hq hp qp) hl hm (band_left fq) (band_left fp)
      (band_right fq) (band_right fp))

noncomputable def npar (A : Nat → Nat → Bool) (v b p l : Nat) : Nat :=
  cnt b (fun m => A p m && Nat.beq (meet A v l m) 0)

theorem deg_eq_size_add_npar {A : Nat → Nat → Bool} {v b p l : Nat}
    (hj : ∀ p q, p < v → q < v → p ≠ q → joint A b p q = 1)
    (hp : p < v) (hl : l < b) (hpl : A p l = false) : deg A b p = size A v l + npar A v b p l := by
  apply zcast_inj
  have h1 := antiflag_count A v b p l
  have e1 : S v (fun q => ind (A q l) * (joint A b p q : Int)) = (size A v l : Int) := by
    rw [size_S]
    apply S_congr
    intro q hq
    cases hql : A q l with
    | false => exact zzero_mul _
    | true =>
      rw [hj p q hp hq (fun e => by rw [e, hql] at hpl; exact nomatch hpl)]; rfl
  rw [Int.natCast_add, ← e1, h1, npar, cnt_S, deg_S, ← S_add]
  apply S_congr
  intro m hm
  show ind (A p m) = ind (A p m) * (meet A v l m : Int) + ind (A p m && Nat.beq (meet A v l m) 0)
  cases hpm : A p m with
  | false => rw [show ind false = 0 from rfl, zzero_mul]; rfl
  | true =>
    cases meet_zero_or_one hj hl hm (ne_line hpm hpl) with
    | inl e => rw [e]; rfl
    | inr e => rw [e]; rfl

theorem npar_eq_one_iff {A : Nat → Nat → Bool} {v b p l : Nat} :
    npar A v b p l = 1 ↔ ∃ m, m < b ∧ (A p m = true ∧ Disj A v l m) ∧
      ∀ k, k < b → A p k = true → Disj A v l k → k = m := by
  constructor
  · intro h
    obtain ⟨m, hm, hf, hu⟩ := cnt_eq_one_iff.1 h
    refine ⟨m, hm, ⟨band_left hf, disj_iff.2 (nbeq_eq (band_right hf))⟩, fun k hk h1 h2 => ?_⟩
    exact hu k hk (band_intro h1 (by rw [disj_iff.1 h2]; rfl))
  · intro ⟨m, hm, ⟨h1, h2⟩, hu⟩
    refine cnt_eq_one_iff.2 ⟨m, hm, band_intro h1 (by rw [disj_iff.1 h2]; rfl), fun k hk hf => ?_⟩
    exact hu k hk (band_left hf) (disj_iff.2 (nbeq_eq (band_right hf)))

theorem aff_deg {A : Nat → Nat → Bool} {v b : Nat} (h : AffPlane A v b) {p l : Nat}
    (hp : p < v) (hl : l < b) (hpl : A p l = false) : deg A b p = size A v l + 1 := by
  rw [deg_eq_size_add_npar (fun p q hp hq hne => h.joint_one hp hq hne) hp hl hpl,
    npar_eq_one_iff.2 (h.par l p hl hp hpl)]

theorem not_true_false {a : Bool} (h : (!a) = true) : a = false := by
  cases a with
  | false => rfl
  | true => exact nomatch h

theorem not_false_true {a : Bool} (h : (!a) = false) : a = true := by
  cases a with
  | true => rfl
  | false => exact nomatch h

theorem aff_point_off {A : Nat → Nat → Bool} {v b : Nat} (h : AffPlane A v b) {l : Nat}
    (hl : l < b) : ∃ p, p < v ∧ A p l = false := by
  cases search v (fun p => !(A p l)) with
  | inl hex => obtain ⟨p, hp, hf⟩ := hex; exact ⟨p, hp, not_true_false hf⟩
  | inr hall =>
    obtain ⟨x, y, z, ⟨hx, hy, hz⟩, _, nc⟩ := h.tri
    exact absurd ⟨not_false_true (hall x hx), not_false_true (hall y hy),
      not_false_true (hall z hz)⟩ (nc l hl)

theorem aff_line_off {A : Nat → Nat → Bool} {v b : Nat} (h : AffPlane A v b) {p : Nat}
    (hp : p < v) : ∃ l, l < b ∧ A p l = false := by
  cases search b (fun l => !(A p l)) with
  | inl hex => obtain ⟨l, hl, hf⟩ := hex; exact ⟨l, hl, not_true_false hf⟩
  | inr hall =>
    exfalso
    obtain ⟨x, y, z, ⟨hx, hy, hz⟩, ⟨xy, xz, yz⟩, nc⟩ := h.tri
    obtain ⟨l1, h1, ⟨x1, y1⟩, _⟩ := h.join x y hx hy xy
    obtain ⟨l2, h2, ⟨x2, z2⟩, _⟩ := h.join x z hx hz xz
    obtain ⟨l3, h3, ⟨y3, z3⟩, _⟩ := h.join y z hy hz yz
    have on : ∀ l, l < b → A p l = true := fun l hl => not_false_true (hall l hl)
    by_cases e : p = x
    · subst e; exact nc l3 h3 ⟨on l3 h3, y3, z3⟩
    · have e12 : l1 = l2 := line_unique (h.joint_one hp hx e) h1 h2 (on l1 h1) x1 (on l2 h2) x2
      subst e12; exact nc l1 h1 ⟨x1, y1, z2⟩

theorem aff_line_avoiding {A : Nat → Nat → Bool} {v b : Nat} (h : AffPlane A v b) {p q : Nat}
    (hp : p < v) (hq : q < v) : ∃ l, l < b ∧ A p l = false ∧ A q l = false := by
  by_cases e : p = q
  · subst e
    obtain ⟨l, hl, h1⟩ := aff_line_off h hp
    exact ⟨l, hl, h1, h1⟩
  · obtain ⟨l, hl, ⟨pl, ql⟩, _⟩ := h.join p q hp hq e
    obtain ⟨c, hc, hcl⟩ := aff_point_off h hl
    obtain ⟨m, hm, ⟨_, hd⟩, _⟩ := h.par l c hl hc hcl
    have off : ∀ x, x < v → A x l = true → A x m = false := by
      intro x hx hxl
      cases hxm : A x m with
      | false => rfl
      | true => exact absurd ⟨hxl, hxm⟩ (hd x hx)
    exact ⟨m, hm, off p hp pl, off q hq ql⟩

theorem two_le_cnt {n a c : Nat} {f : Nat → Bool} (ha : a < n) (hc : c < n)
    (fa : f a = true) (fc : f c = true) (ac : c ≠ a) : 2 ≤ cnt n f := by
  rw [cnt_erase_eq ha fa]
  refine Nat.succ_le_succ (cnt_pos hc (band_intro fc ?_))
  cases e : Nat.beq c a with
  | false => rfl
  | true => exact absurd (nbeq_eq e) ac

theorem aff_counts {A : Nat → Nat → Bool} {v b n : Nat} (h : IsBIBD A v b (n+1) n 1)
    (hv : 0 < v) (hn : 0 < n) : v = n * n ∧ b = n * n + n := by
  have h1 := point_identity h.toIs2Design hv
  rw [h.deg_eq 0 hv, Nat.one_mul, Nat.add_right_comm, Nat.add_assoc,
    Nat.sub_one_add_one_eq_of_pos hv, Nat.add_one_mul, Nat.add_comm (n*n)] at h1
  have hvn : v = n * n := (nadd_left_cancel h1).symm
  refine ⟨hvn, ?_⟩
  have h2 := bk_eq_vr h
  rw [hvn, nmul_assoc, Nat.mul_comm n (n * (n+1))] at h2
  have h3 : b = n * (n+1) :=
    Nat.le_antisymm (Nat.le_of_mul_le_mul_right (Nat.le_of_eq h2) hn)
      (Nat.le_of_mul_le_mul_right (Nat.le_of_eq h2.symm) hn)
  exact h3.trans (Nat.mul_succ n n)

theorem aff_order {A : Nat → Nat → Bool} {v b : Nat} (h : AffPlane A v b) :
    ∃ n, 2 ≤ n ∧ (∀ l, l < b → size A v l = n) ∧ (∀ p, p < v → deg A b p = n+1) ∧
      v = n * n ∧ b = n * n + n := by
  obtain ⟨x, y, z, ⟨hx, hy, hz⟩, ⟨xy, xz, yz⟩, nc⟩ := h.tri
  obtain ⟨m0, hm0, hxm⟩ := aff_line_off h hx
  have hdx := aff_deg h hx hm0 hxm
  have hdeg : ∀ p, p < v → deg A b p = size A v m0 + 1 := by
    intro p hp
    obtain ⟨m, hm, h1, h2⟩ := aff_line_avoiding h hp hx
    rw [aff_deg h hp hm h1, ← aff_deg h hx hm h2, hdx]
  have hsize : ∀ l, l < b → size A v l = size A v m0 := by
    intro l hl
    obtain ⟨p, hp, hpl⟩ := aff_point_off h hl
    exact Nat.succ.inj ((aff_deg h hp hl hpl).symm.trans (hdeg p hp))
  obtain ⟨l1, h1, ⟨x1, y1⟩, _⟩ := h.join x y hx hy xy
  have hn : 2 ≤ size A v m0 := by
    rw [← hsize l1 h1]; exact two_le_cnt hx hy x1 y1 (fun e => xy e.symm)
  have hB : IsBIBD A v b (size A v m0 + 1) (size A v m0) 1 :=
    { size_eq := hsize, joint_eq := fun p q hp hq hne => h.joint_one hp hq hne, deg_eq := hdeg }
  have hc := aff_counts hB (Nat.lt_of_le_of_lt (Nat.zero_le x) hx)
    (Nat.lt_of_lt_of_le (Nat.succ_pos 1) hn)
  exact ⟨size A v m0, hn, hsize, hdeg, hc.1, hc.2⟩

theorem aff_of_design {A : Nat → Nat → Bool} {n b : Nat} (hn : 2 ≤ n)
    (h : Is2Design A (n*n) b n 1) : b = n*n+n ∧ AffPlane A (n*n) b := by
  have hn0 : 0 < n := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hn
  have hv : 0 < n*n := Nat.mul_pos hn0 hn0
  have hB := h.toBIBD hn hv
  have hr : deg A b 0 = n+1 := by
    have h1 := point_identity h hv

    obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, (Nat.sub_one_add_one_eq_of_pos hn0).symm⟩
    have hm : 0 < m := Nat.lt_of_succ_le (Nat.le_of_succ_le_succ hn)
    rw [Nat.one_mul, Nat.mul_succ, Nat.add_comm] at h1
    have h2 := nadd_left_cancel h1
    have h3 : (m+1)*(m+1) - 1 = (m+1+1) * m := by
      apply nsub_eq_of_eq_add
      exact zcast_inj (ring1 (m : Int) (fun m => (m+1)*(m+1)) (fun m => (m+1+1)*m+1) rfl)
    rw [h3] at h2
    exact Nat.le_antisymm (Nat.le_of_mul_le_mul_right (Nat.le_of_eq h2) hm)
      (Nat.le_of_mul_le_mul_right (Nat.le_of_eq h2.symm) hm)
  rw [hr] at hB
  have hb := (aff_counts hB hv hn0).2
  refine ⟨hb, ⟨fun p q hp hq hne => joint_eq_one_iff.1 (h.joint_eq p q hp hq hne), ?_, ?_⟩⟩
  · intro l p hl hp hpl
    apply npar_eq_one_iff.1
    have h1 := deg_eq_size_add_npar h.joint_eq hp hl hpl
    rw [hB.deg_eq p hp, h.size_eq l hl] at h1
    exact (nadd_left_cancel h1).symm
  · have hb0 : 0 < b := by rw [hb]; exact Nat.add_pos_right _ hn0
    have s0 : 2 ≤ size A (n*n) 0 := by rw [h.size_eq 0 hb0]; exact hn
    obtain ⟨x, hx, x0, _⟩ := exists_avoid1 s0 0
    obtain ⟨y, hy, y0, yx⟩ := exists_avoid1 s0 x

    have hoff : 0 < cnt (n*n) (fun q => !(A q 0)) := by
      apply Nat.pos_of_ne_zero
      intro e
      have h1 := cnt_not (n*n) (fun q => A q 0)
      rw [e, Nat.zero_add, show cnt (n*n) (fun q => A q 0) = n from h.size_eq 0 hb0] at h1
      have h2 : n * 1 < n * n := Nat.mul_lt_mul_of_pos_left hn hn0
      rw [Nat.mul_one, ← h1] at h2; exact Nat.lt_irrefl _ h2
    obtain ⟨z, hz, hz0⟩ := exists_of_cnt_pos hoff
    have z0 : A z 0 = false := not_true_false hz0
    have nez : ∀ t, A t 0 = true → t ≠ z := fun t ht e => by rw [e, z0] at ht; exact nomatch ht
    refine ⟨x, y, z, ⟨hx, hy, hz⟩, ⟨fun e => yx e.symm, nez x x0, nez y y0⟩, ?_⟩
    intro l hl ⟨a1, a2, a3⟩
    have e : l = 0 := line_unique (h.joint_eq y x hy hx yx) hl hb0 a2 a1 y0 x0
    rw [e, z0] at a3; exact nomatch a3

theorem aff_iff_design {A : Nat → Nat → Bool} {v b : Nat} :
    AffPlane A v b ↔ ∃ n, 2 ≤ n ∧ v = n*n ∧ Is2Design A v b n 1 := by
  constructor
  · intro h
    obtain ⟨n, hn, hs, _, hv, _⟩ := aff_order h
    exact ⟨n, hn, hv, ⟨hs, fun p q hp hq hne => h.joint_one hp hq hne⟩⟩
  · intro ⟨n, hn, hv, h⟩
    subst hv; exact (aff_of_design hn h).2

def Par (A : Nat → Nat → Bool) (v l m : Nat) : Prop := l = m ∨ Disj A v l m

theorem par_refl (A : Nat → Nat → Bool) (v l : Nat) : Par A v l l := Or.inl rfl
theorem par_symm {A : Nat → Nat → Bool} {v l m : Nat} (h : Par A v l m) : Par A v m l :=
  h.elim (fun e => Or.inl e.symm) (fun d => Or.inr d.symm)

theorem par_trans {A : Nat → Nat → Bool} {v b : Nat} (h : AffPlane A v b) {l m k : Nat}
    (hl : l < b) (hm : m < b) (hk : k < b) (h1 : Par A v l m) (h2 : Par A v m k) : Par A v l k := by
  cases h1 with
  | inl e => rw [e]; exact h2
  | inr d1 =>
    cases h2 with
    | inl e => rw [← e]; exact Or.inr d1
    | inr d2 =>
      by_cases e : l = k
      · exact Or.inl e
      · right
        intro q hq ⟨ql, qk⟩
        have qm : A q m = false := by
          cases e' : A q m with
          | false => rfl
          | true => exact absurd ⟨ql, e'⟩ (d1 q hq)
        obtain ⟨t, _, _, hu⟩ := h.par m q hm hq qm
        exact e ((hu l hl ql d1.symm).trans (hu k hk qk d2).symm)

noncomputable def parB (A : Nat → Nat → Bool) (v l m : Nat) : Bool :=
  Nat.beq l m || Nat.beq (meet A v l m) 0

theorem parB_iff {A : Nat → Nat → Bool} {v l m : Nat} : parB A v l m = true ↔ Par A v l m := by
  unfold parB
  constructor
  · intro h
    cases e : Nat.beq l m with
    | true => exact Or.inl (nbeq_eq e)
    | false => rw [e] at h; exact Or.inr (disj_iff.2 (nbeq_eq h))
  · intro h
    cases h with
    | inl e => rw [e, nbeq_refl]; rfl
    | inr d => rw [disj_iff.1 d]; cases Nat.beq l m <;> rfl

theorem parB_symm (A : Nat → Nat → Bool) (v l m : Nat) : parB A v l m = parB A v m l := by
  cases e : parB A v l m with
  | true => exact (parB_iff.2 (par_symm (parB_iff.1 e))).symm
  | false =>
    cases e' : parB A v m l with
    | false => rfl
    | true => rw [parB_iff.2 (par_symm (parB_iff.1 e'))] at e; exact nomatch e

theorem par_class_partition {A : Nat → Nat → Bool} {v b : Nat} (h : AffPlane A v b) {l p : Nat}
    (hl : l < b) (hp : p < v) : cnt b (fun m => A p m && parB A v l m) = 1 := by
  apply cnt_eq_one_iff.2
  cases hpl : A p l with
  | true =>
    refine ⟨l, hl, band_intro hpl (parB_iff.2 (par_refl A v l)), fun m _ hf => ?_⟩
    cases parB_iff.1 (band_right hf) with
    | inl e => exact e.symm
    | inr d => exact absurd ⟨hpl, band_left hf⟩ (d p hp)
  | false =>
    obtain ⟨m, hm, ⟨pm, d⟩, hu⟩ := h.par l p hl hp hpl
    refine ⟨m, hm, band_intro pm (parB_iff.2 (Or.inr d)), fun k hk hf => ?_⟩
    cases parB_iff.1 (band_right hf) with
    | inl e => rw [← e, hpl] at hf; exact nomatch hf
    | inr d' => exact hu k hk (band_left hf) d'

theorem par_class_size {A : Nat → Nat → Bool} {v b n : Nat} (h : AffPlane A v b)
    (hn : 0 < n) (hs : ∀ m, m < b → size A v m = n) (hv : v = n * n) {l : Nat} (hl : l < b) :
    cnt b (fun m => parB A v l m) = n := by
  have h1 : S v (fun p => S b (fun m => ind (A p m) * ind (parB A v l m))) = (v : Int) := by
    rw [S_congr (g := fun _ => 1), S_const, zmul_one]
    intro p hp
    rw [← show ((1 : Nat) : Int) = 1 from rfl, ← par_class_partition h hl hp, cnt_S]
    exact S_congr (fun m _ => (ind_and _ _).symm)
  have h2 : S v (fun p => S b (fun m => ind (A p m) * ind (parB A v l m)))
      = (n : Int) * (cnt b (fun m => parB A v l m) : Int) := by
    rw [S_swap, cnt_S, ← S_mul]
    exact S_congr (fun m hm => by rw [S_mul_right, ← size_S, hs m hm])
  have h3 : n * cnt b (fun m => parB A v l m) = n * n := by
    apply zcast_inj
    rw [Int.natCast_mul, ← h2, h1, hv]
  exact Nat.le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_eq h3) hn)
    (Nat.le_of_mul_le_mul_left (Nat.le_of_eq h3.symm) hn)

theorem order_inj {n m : Nat} (h : n * n + n = m * m + m) : n = m := by
  have key : ∀ {n m : Nat}, n * n + n = m * m + m → ¬ n < m := by
    intro n m h hlt
    have h1 : n * n ≤ m * m := Nat.mul_self_le_mul_self (Nat.le_of_lt hlt)
    have h2 := Nat.add_lt_add_of_le_of_lt h1 hlt
    rw [h] at h2; exact Nat.lt_irrefl _ h2
  exact Nat.le_antisymm (Nat.le_of_not_lt (key h.symm)) (Nat.le_of_not_lt (key h))

theorem proj_delete_line {A : Nat → Nat → Bool} {n b l0 : Nat}
    (h : ProjPlane A (n*n+n+1) b) (hl0 : l0 < b) :
    AffPlane (residual A (n*n+n+1) l0) (n*n) (n*n+n) := by
  obtain ⟨n', hn, hs, _, hv, hb⟩ := proj_order h
  have e : n = n' := order_inj (Nat.succ.inj hv)
  subst e
  subst hb
  have hD : Is2Design A (n*n+n+1) (n*n+n+1) (n+1) 1 :=
    ⟨hs, fun p q hp hq hne => h.joint_one hp hq hne⟩
  have hR := residual_design hD (Nat.le_succ_of_le hn) hl0
  have e1 : n*n+n+1 - (n+1) = n*n := nadd_sub_cancel (n*n) (n+1)
  rw [e1] at hR
  exact (aff_of_design hn hR).2

theorem cnt_split (m k : Nat) (f : Nat → Bool) :
    cnt (m + k) f = cnt m f + cnt k (fun i => f (m + i)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show cnt (m+k) f + (f (m+k)).toNat = cnt m f + (cnt k (fun i => f (m+i)) + (f (m+k)).toNat)
    rw [ih, Nat.add_assoc]

noncomputable def completion (A : Nat → Nat → Bool) (n : Nat) : Nat → Nat → Bool := fun p l =>
  if p < n*n then (if l < n*n+n then A p l else false)
  else (if l < n*n+n then parB A (n*n) (enum (n*n+n) (fun m => A 0 m) (p - n*n)) l else true)

theorem completion_old (A : Nat → Nat → Bool) (n : Nat) {p l : Nat} (hp : p < n*n)
    (hl : l < n*n+n) : completion A n p l = A p l :=
  (ite_eq_left hp).trans (ite_eq_left hl)

theorem completion_old_inf (A : Nat → Nat → Bool) (n : Nat) {p : Nat} (hp : p < n*n) :
    completion A n p (n*n+n) = false :=
  (ite_eq_left hp).trans (ite_eq_right (Nat.lt_irrefl _))

theorem completion_new (A : Nat → Nat → Bool) (n i : Nat) {l : Nat} (hl : l < n*n+n) :
    completion A n (n*n+i) l = parB A (n*n) (enum (n*n+n) (fun m => A 0 m) i) l := by
  have h1 : ¬ n*n+i < n*n := Nat.not_lt_of_le (Nat.le_add_right _ _)
  have h2 : n*n+i - n*n = i := nadd_sub_cancel_left i (n*n)
  refine (ite_eq_right h1).trans ((ite_eq_left hl).trans ?_)
  rw [h2]

theorem completion_new_inf (A : Nat → Nat → Bool) (n i : Nat) :
    completion A n (n*n+i) (n*n+n) = true :=
  (ite_eq_right (Nat.not_lt_of_le (Nat.le_add_right _ _))).trans (ite_eq_right (Nat.lt_irrefl _))

theorem aff_completion {A : Nat → Nat → Bool} {n b : Nat} (h : AffPlane A (n*n) b) :
    ProjPlane (completion A n) (n*n+n+1) (n*n+n+1) := by
  obtain ⟨n', hn, hs, hd, hv, hb⟩ := aff_order h
  have e : n = n' := by
    have key : ∀ {n m : Nat}, n * n = m * m → ¬ n < m := by
      intro n m h hlt
      have h2 := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
      rw [h] at h2; exact Nat.lt_irrefl _ h2
    exact Nat.le_antisymm (Nat.le_of_not_lt (key hv.symm)) (Nat.le_of_not_lt (key hv))
  subst e
  subst hb
  have hn0 : 0 < n := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hn
  have h0 : 0 < n*n := Nat.mul_pos hn0 hn0
  have hdeg0 : cnt (n*n+n) (fun m => A 0 m) = n+1 := hd 0 h0

  have mixed : ∀ p i, p < n*n → i < n+1 →
      joint (completion A n) (n*n+n+1) p (n*n+i) = 1 := by
    intro p i hp hi
    rw [← hdeg0] at hi
    show cnt (n*n+n) _ + (completion A n p (n*n+n) && completion A n (n*n+i) (n*n+n)).toNat = 1
    rw [completion_old_inf A n hp, cnt_congr (g := fun m => A p m
      && parB A (n*n) (enum (n*n+n) (fun m => A 0 m) i) m)]
    · exact par_class_partition h (enum_spec hi).1 hp
    · intro l hl; rw [completion_old A n hp hl, completion_new A n i hl]
  refine (proj_of_design hn ⟨?_, ?_⟩).2
  ·
    intro l hl
    show cnt (n*n + (n+1)) (fun p => completion A n p l) = n+1
    rw [cnt_split]
    cases Nat.lt_succ_iff_lt_or_eq.1 hl with
    | inl hlt =>
      rw [cnt_congr (fun p hp => completion_old A n hp hlt),
        cnt_congr (fun i _ => completion_new A n i hlt),
        show cnt (n*n) (fun p => A p l) = n from hs l hlt]
      have e2 : cnt (n+1) (fun i => parB A (n*n) (enum (n*n+n) (fun m => A 0 m) i) l) = 1 := by
        rw [← hdeg0, cnt_enum (n*n+n) (fun m => A 0 m) (fun m => parB A (n*n) m l),
          ← par_class_partition h hlt h0]
        exact cnt_congr (fun m _ => by rw [parB_symm])
      rw [e2]
    | inr heq =>
      subst heq
      rw [cnt_eq_zero (fun p hp => completion_old_inf A n hp),
        cnt_all (fun i _ => completion_new_inf A n i), Nat.zero_add]
  ·
    intro p q hp hq hne
    by_cases hp' : p < n*n
    · by_cases hq' : q < n*n
      · show cnt (n*n+n) _ + (completion A n p (n*n+n) && completion A n q (n*n+n)).toNat = 1
        rw [completion_old_inf A n hp', cnt_congr (g := fun m => A p m && A q m)]
        · exact h.joint_one hp' hq' hne
        · intro l hl; rw [completion_old A n hp' hl, completion_old A n hq' hl]
      · obtain ⟨i, rfl⟩ := Nat.le.dest (Nat.le_of_not_lt hq')
        exact mixed p i hp' (Nat.lt_of_add_lt_add_left hq)
    · obtain ⟨i, rfl⟩ := Nat.le.dest (Nat.le_of_not_lt hp')
      have hi : i < n+1 := Nat.lt_of_add_lt_add_left hp
      by_cases hq' : q < n*n
      · rw [joint_comm]; exact mixed q i hq' hi
      · obtain ⟨j, rfl⟩ := Nat.le.dest (Nat.le_of_not_lt hq')
        have hj : j < n+1 := Nat.lt_of_add_lt_add_left hq
        show cnt (n*n+n) _
          + (completion A n (n*n+i) (n*n+n) && completion A n (n*n+j) (n*n+n)).toNat = 1
        rw [completion_new_inf, completion_new_inf, cnt_eq_zero]
        · rfl
        · intro l hl
          rw [completion_new A n i hl, completion_new A n j hl]
          rw [← hdeg0] at hi hj
          have si := enum_spec hi
          have sj := enum_spec hj
          cases e : (parB A (n*n) (enum (n*n+n) (fun m => A 0 m) i) l
            && parB A (n*n) (enum (n*n+n) (fun m => A 0 m) j) l) with
          | false => rfl
          | true =>
            exfalso

            have hP := par_trans h si.1 hl sj.1 (parB_iff.1 (band_left e))
              (par_symm (parB_iff.1 (band_right e)))
            cases hP with
            | inl e' => exact hne (congrArg (n*n + ·) (enum_inj hi hj e'))
            | inr d => exact d 0 h0 ⟨si.2, sj.2⟩

theorem proj_exists_iff_aff_exists (n : Nat) :
    (∃ A, ProjPlane A (n*n+n+1) (n*n+n+1)) ↔ (∃ A, AffPlane A (n*n) (n*n+n)) :=
  ⟨fun ⟨A, h⟩ => ⟨residual A (n*n+n+1) 0, proj_delete_line h (Nat.succ_pos _)⟩,
    fun ⟨A, h⟩ => ⟨completion A n, aff_completion h⟩⟩

end DesignKit
