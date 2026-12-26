import DesignKit.Symmetric
set_option genInjectivity false
set_option genCtorIdx false
namespace DesignKit

def NonCollinear (A : Nat → Nat → Bool) (b x y z : Nat) : Prop :=
  ∀ l, l < b → ¬ (A x l = true ∧ A y l = true ∧ A z l = true)

structure Quadrangle (A : Nat → Nat → Bool) (v b w x y z : Nat) : Prop where
  hw : w < v
  hx : x < v
  hy : y < v
  hz : z < v
  wx : w ≠ x
  wy : w ≠ y
  wz : w ≠ z
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  wxy : NonCollinear A b w x y
  wxz : NonCollinear A b w x z
  wyz : NonCollinear A b w y z
  xyz : NonCollinear A b x y z

structure ProjPlane (A : Nat → Nat → Bool) (v b : Nat) : Prop where

  join : ∀ p q, p < v → q < v → p ≠ q →
    ∃ l, l < b ∧ (A p l = true ∧ A q l = true) ∧
      ∀ m, m < b → A p m = true → A q m = true → m = l

  cross : ∀ l m, l < b → m < b → l ≠ m →
    ∃ p, p < v ∧ (A p l = true ∧ A p m = true) ∧
      ∀ q, q < v → A q l = true → A q m = true → q = p

  quad : ∃ w x y z, Quadrangle A v b w x y z

theorem joint_eq_one_iff {A : Nat → Nat → Bool} {b p q : Nat} :
    joint A b p q = 1 ↔ ∃ l, l < b ∧ (A p l = true ∧ A q l = true) ∧
      ∀ m, m < b → A p m = true → A q m = true → m = l := by
  constructor
  · intro h
    obtain ⟨l, hl, hf, hu⟩ := cnt_eq_one_iff.1 h
    exact ⟨l, hl, ⟨band_left hf, band_right hf⟩, fun m hm h1 h2 => hu m hm (band_intro h1 h2)⟩
  · intro ⟨l, hl, hf, hu⟩
    exact cnt_eq_one_iff.2 ⟨l, hl, band_intro hf.1 hf.2,
      fun m hm h => hu m hm (band_left h) (band_right h)⟩

theorem line_unique {A : Nat → Nat → Bool} {b p q l m : Nat} (h : joint A b p q = 1)
    (hl : l < b) (hm : m < b) (h1 : A p l = true) (h2 : A q l = true)
    (h3 : A p m = true) (h4 : A q m = true) : l = m := by
  obtain ⟨k, _, _, hu⟩ := joint_eq_one_iff.1 h
  exact (hu l hl h1 h2).trans (hu m hm h3 h4).symm

theorem ProjPlane.joint_one {A : Nat → Nat → Bool} {v b : Nat} (h : ProjPlane A v b)
    {p q : Nat} (hp : p < v) (hq : q < v) (hne : p ≠ q) : joint A b p q = 1 :=
  joint_eq_one_iff.2 (h.join p q hp hq hne)

theorem ProjPlane.meet_one {A : Nat → Nat → Bool} {v b : Nat} (h : ProjPlane A v b)
    {l m : Nat} (hl : l < b) (hm : m < b) (hne : l ≠ m) : meet A v l m = 1 :=
  joint_eq_one_iff (A := tr A).2 (h.cross l m hl hm hne)

theorem point_unique {A : Nat → Nat → Bool} {v l m p q : Nat} (h : meet A v l m = 1)
    (hp : p < v) (hq : q < v) (h1 : A p l = true) (h2 : A p m = true)
    (h3 : A q l = true) (h4 : A q m = true) : p = q :=
  line_unique (A := tr A) h hp hq h1 h2 h3 h4

theorem nc_swap12 {A : Nat → Nat → Bool} {b x y z : Nat} (h : NonCollinear A b x y z) :
    NonCollinear A b y x z := fun l hl ⟨h1, h2, h3⟩ => h l hl ⟨h2, h1, h3⟩
theorem nc_swap23 {A : Nat → Nat → Bool} {b x y z : Nat} (h : NonCollinear A b x y z) :
    NonCollinear A b x z y := fun l hl ⟨h1, h2, h3⟩ => h l hl ⟨h1, h3, h2⟩

theorem ne_line {A : Nat → Nat → Bool} {p l m : Nat} (h1 : A p l = true) (h2 : A p m = false) :
    m ≠ l := by
  intro e; rw [e, h1] at h2; exact nomatch h2

theorem proj_dual {A : Nat → Nat → Bool} {v b : Nat} (h : ProjPlane A v b) :
    ProjPlane (tr A) b v where
  join := h.cross
  cross := h.join
  quad := by
    obtain ⟨w, x, y, z, Q⟩ := h.quad
    obtain ⟨l1, h1, ⟨h1w, h1x⟩, _⟩ := h.join w x Q.hw Q.hx Q.wx
    obtain ⟨l2, h2, ⟨h2x, h2y⟩, _⟩ := h.join x y Q.hx Q.hy Q.xy
    obtain ⟨l3, h3, ⟨h3y, h3z⟩, _⟩ := h.join y z Q.hy Q.hz Q.yz
    obtain ⟨l4, h4, ⟨h4w, h4z⟩, _⟩ := h.join w z Q.hw Q.hz Q.wz
    have n12 : l1 ≠ l2 := fun e => Q.wxy l1 h1 ⟨h1w, h1x, by rw [e]; exact h2y⟩
    have n13 : l1 ≠ l3 := fun e => Q.wxy l1 h1 ⟨h1w, h1x, by rw [e]; exact h3y⟩
    have n14 : l1 ≠ l4 := fun e => Q.wxz l1 h1 ⟨h1w, h1x, by rw [e]; exact h4z⟩
    have n23 : l2 ≠ l3 := fun e => Q.xyz l2 h2 ⟨h2x, h2y, by rw [e]; exact h3z⟩
    have n24 : l2 ≠ l4 := fun e => Q.xyz l2 h2 ⟨h2x, h2y, by rw [e]; exact h4z⟩
    have n34 : l3 ≠ l4 := fun e => Q.wyz l3 h3 ⟨by rw [e]; exact h4w, h3y, h3z⟩
    refine ⟨l1, l2, l3, l4, ⟨h1, h2, h3, h4, n12, n13, n14, n23, n24, n34, ?_, ?_, ?_, ?_⟩⟩
    · intro p hp ⟨a1, a2, a3⟩
      have e : p = x := point_unique (h.meet_one h1 h2 n12) hp Q.hx a1 a2 h1x h2x
      subst e; exact Q.xyz l3 h3 ⟨a3, h3y, h3z⟩
    · intro p hp ⟨a1, a2, a4⟩
      have e : p = x := point_unique (h.meet_one h1 h2 n12) hp Q.hx a1 a2 h1x h2x
      subst e; exact Q.wxz l4 h4 ⟨h4w, a4, h4z⟩
    · intro p hp ⟨a1, a3, a4⟩
      have e : p = z := point_unique (h.meet_one h3 h4 n34) hp Q.hz a3 a4 h3z h4z
      subst e; exact Q.wxz l1 h1 ⟨h1w, h1x, a1⟩
    · intro p hp ⟨a2, a3, a4⟩
      have e : p = y := point_unique (h.meet_one h2 h3 n23) hp Q.hy a2 a3 h2y h3y
      subst e; exact Q.wyz l4 h4 ⟨h4w, a4, h4z⟩

theorem proj_dual_iff {A : Nat → Nat → Bool} {v b : Nat} :
    ProjPlane A v b ↔ ProjPlane (tr A) b v := ⟨proj_dual, proj_dual⟩

theorem antiflag_count (A : Nat → Nat → Bool) (v b p l : Nat) :
    S v (fun q => ind (A q l) * (joint A b p q : Int))
      = S b (fun m => ind (A p m) * (meet A v l m : Int)) := by
  have e1 : S v (fun q => ind (A q l) * (joint A b p q : Int))
      = S v (fun q => S b (fun m => ind (A q l) * (ind (A p m) * ind (A q m)))) :=
    S_congr (fun q _ => by rw [joint_S, S_mul])
  rw [e1, S_swap]
  apply S_congr
  intro m _
  rw [meet_S, ← S_mul]
  exact S_congr (fun q _ => zmul_left_comm _ _ _)

theorem size_eq_deg {A : Nat → Nat → Bool} {v b : Nat} (h : ProjPlane A v b) {p l : Nat}
    (hp : p < v) (hl : l < b) (hpl : A p l = false) : size A v l = deg A b p := by
  apply zcast_inj
  have h1 := antiflag_count A v b p l
  have e1 : S v (fun q => ind (A q l) * (joint A b p q : Int)) = (size A v l : Int) := by
    rw [size_S]
    apply S_congr
    intro q hq
    cases hql : A q l with
    | false => exact zzero_mul _
    | true =>
      rw [h.joint_one hp hq (fun e => by rw [e, hql] at hpl; exact nomatch hpl)]; rfl
  have e2 : S b (fun m => ind (A p m) * (meet A v l m : Int)) = (deg A b p : Int) := by
    rw [deg_S]
    apply S_congr
    intro m hm
    cases hpm : A p m with
    | false => exact zzero_mul _
    | true => rw [h.meet_one hl hm (ne_line hpm hpl)]; rfl
  rw [← e1, h1, e2]

theorem no_split_quad {A : Nat → Nat → Bool} {v b : Nat} (h : ProjPlane A v b) {l m : Nat}
    (hl : l < b) (hm : m < b) (cov : ∀ p, p < v → A p l = true ∨ A p m = true)
    {w x y z : Nat} (hw : w < v) (hx : x < v) (hy : y < v) (hz : z < v)
    (wy : w ≠ y) (xz : x ≠ z)
    (wxy : NonCollinear A b w x y) (wxz : NonCollinear A b w x z)
    (wyz : NonCollinear A b w y z) (xyz : NonCollinear A b x y z)
    (wl : A w l = true) (xl : A x l = true) (ym : A y m = true) (zm : A z m = true) : False := by
  obtain ⟨g, hg, ⟨gw, gy⟩, _⟩ := h.join w y hw hy wy
  obtain ⟨k, hk, ⟨kx, kz⟩, _⟩ := h.join x z hx hz xz
  have gk : g ≠ k := fun e => wxy g hg ⟨gw, by rw [e]; exact kx, gy⟩
  obtain ⟨e, he, ⟨eg, ek⟩, _⟩ := h.cross g k hg hk gk
  cases cov e he with
  | inl el =>
    have gl : g ≠ l := fun e' => wxy l hl ⟨wl, xl, by rw [← e']; exact gy⟩
    have ew : e = w := point_unique (h.meet_one hg hl gl) he hw eg el gw wl
    subst ew; exact wxz k hk ⟨ek, kx, kz⟩
  | inr em =>
    have gm : g ≠ m := fun e' => wyz m hm ⟨by rw [← e']; exact gw, ym, zm⟩
    have ey : e = y := point_unique (h.meet_one hg hm gm) he hy eg em gy ym
    subst ey; exact xyz k hk ⟨kx, ek, kz⟩

theorem point_off_two_lines {A : Nat → Nat → Bool} {v b : Nat} (h : ProjPlane A v b) {l m : Nat}
    (hl : l < b) (hm : m < b) : ∃ p, p < v ∧ A p l = false ∧ A p m = false := by
  cases search v (fun p => !(A p l) && !(A p m)) with
  | inl hex =>
    obtain ⟨p, hp, hf⟩ := hex
    refine ⟨p, hp, ?_, ?_⟩
    · have := band_left hf
      cases e : A p l with
      | false => rfl
      | true => rw [e] at this; exact nomatch this
    · have := band_right hf
      cases e : A p m with
      | false => rfl
      | true => rw [e] at this; exact nomatch this
  | inr hall =>
    exfalso
    have cov : ∀ p, p < v → A p l = true ∨ A p m = true := by
      intro p hp
      have h1 : (!(A p l) && !(A p m)) = false := hall p hp
      cases e : A p l with
      | true => exact Or.inl rfl
      | false =>
        cases e' : A p m with
        | true => exact Or.inr rfl
        | false => rw [e, e'] at h1; exact nomatch h1
    have cov' : ∀ p, p < v → A p m = true ∨ A p l = true := fun p hp => (cov p hp).symm
    obtain ⟨w, x, y, z, Q⟩ := h.quad
    have yx : y ≠ x := fun e => Q.xy e.symm
    have zx : z ≠ x := fun e => Q.xz e.symm
    have zy : z ≠ y := fun e => Q.yz e.symm
    cases cov w Q.hw with
    | inl wl =>
      cases cov x Q.hx with
      | inl xl =>
        cases cov y Q.hy with
        | inl yl => exact Q.wxy l hl ⟨wl, xl, yl⟩
        | inr ym =>
          cases cov z Q.hz with
          | inl zl => exact Q.wxz l hl ⟨wl, xl, zl⟩
          | inr zm =>
            exact no_split_quad h hl hm cov Q.hw Q.hx Q.hy Q.hz Q.wy Q.xz
              Q.wxy Q.wxz Q.wyz Q.xyz wl xl ym zm
      | inr xm =>
        cases cov y Q.hy with
        | inl yl =>
          cases cov z Q.hz with
          | inl zl => exact Q.wyz l hl ⟨wl, yl, zl⟩
          | inr zm =>
            exact no_split_quad h hl hm cov Q.hw Q.hy Q.hx Q.hz Q.wx Q.yz
              (nc_swap23 Q.wxy) Q.wyz Q.wxz (nc_swap12 Q.xyz) wl yl xm zm
        | inr ym =>
          cases cov z Q.hz with
          | inl zl =>
            exact no_split_quad h hl hm cov Q.hw Q.hz Q.hx Q.hy Q.wx zy
              (nc_swap23 Q.wxz) (nc_swap23 Q.wyz) Q.wxy (nc_swap12 (nc_swap23 Q.xyz)) wl zl xm ym
          | inr zm => exact Q.xyz m hm ⟨xm, ym, zm⟩
    | inr wm =>
      cases cov x Q.hx with
      | inr xm =>
        cases cov y Q.hy with
        | inr ym => exact Q.wxy m hm ⟨wm, xm, ym⟩
        | inl yl =>
          cases cov z Q.hz with
          | inr zm => exact Q.wxz m hm ⟨wm, xm, zm⟩
          | inl zl =>
            exact no_split_quad h hm hl cov' Q.hw Q.hx Q.hy Q.hz Q.wy Q.xz
              Q.wxy Q.wxz Q.wyz Q.xyz wm xm yl zl
      | inl xl =>
        cases cov y Q.hy with
        | inr ym =>
          cases cov z Q.hz with
          | inr zm => exact Q.wyz m hm ⟨wm, ym, zm⟩
          | inl zl =>
            exact no_split_quad h hm hl cov' Q.hw Q.hy Q.hx Q.hz Q.wx Q.yz
              (nc_swap23 Q.wxy) Q.wyz Q.wxz (nc_swap12 Q.xyz) wm ym xl zl
        | inl yl =>
          cases cov z Q.hz with
          | inr zm =>
            exact no_split_quad h hm hl cov' Q.hw Q.hz Q.hx Q.hy Q.wx zy
              (nc_swap23 Q.wxz) (nc_swap23 Q.wyz) Q.wxy (nc_swap12 (nc_swap23 Q.xyz)) wm zm xl yl
          | inl zl => exact Q.xyz l hl ⟨xl, yl, zl⟩

theorem line_off_point {A : Nat → Nat → Bool} {v b : Nat} (h : ProjPlane A v b) {p : Nat}
    (hp : p < v) : ∃ l, l < b ∧ A p l = false := by
  obtain ⟨l, hl, h1, _⟩ := point_off_two_lines (proj_dual h) hp hp
  exact ⟨l, hl, h1⟩

theorem cnt_erase_eq {n x : Nat} {f : Nat → Bool} (hx : x < n) (hf : f x = true) :
    cnt n f = cnt n (fun i => f i && !(Nat.beq i x)) + 1 := by
  apply Nat.le_antisymm (cnt_erase n x f)
  apply Nat.lt_of_not_le
  intro hle
  have h1 := subset_of_cnt_eq (f := f) (g := fun i => !(Nat.beq i x)) hle hx hf
  exact beq_ne h1 rfl

theorem three_le_cnt {n a c d : Nat} {f : Nat → Bool} (ha : a < n) (hc : c < n) (hd : d < n)
    (fa : f a = true) (fc : f c = true) (fd : f d = true) (ac : c ≠ a) (ad : d ≠ a) (cd : d ≠ c) :
    3 ≤ cnt n f := by
  have nb : ∀ {i j : Nat}, i ≠ j → (!(Nat.beq i j)) = true := by
    intro i j hij
    cases e : Nat.beq i j with
    | false => rfl
    | true => exact absurd (nbeq_eq e) hij
  rw [cnt_erase_eq ha fa,
    cnt_erase_eq (f := fun i => f i && !(Nat.beq i a)) hc (band_intro fc (nb ac))]
  exact Nat.succ_le_succ (Nat.succ_le_succ (cnt_pos hd
    (band_intro (band_intro fd (nb ad)) (nb cd))))

theorem plane_counts {A : Nat → Nat → Bool} {v b n : Nat} (h : IsBIBD A v b (n+1) (n+1) 1)
    (hv : 0 < v) : v = n * n + n + 1 ∧ b = n * n + n + 1 := by
  have h1 := lam_pred_eq h hv
  rw [Nat.one_mul] at h1
  have hvn : v = n * n + n + 1 := by
    have h2 : v - 1 = n * n + n := h1.trans (Nat.add_one_mul n n)
    rw [← h2]; exact (Nat.sub_one_add_one_eq_of_pos hv).symm
  have hb : b = v := by
    have h2 := bk_eq_vr h
    exact Nat.le_antisymm (Nat.le_of_mul_le_mul_right (Nat.le_of_eq h2) (Nat.succ_pos n))
      (Nat.le_of_mul_le_mul_right (Nat.le_of_eq h2.symm) (Nat.succ_pos n))
  exact ⟨hvn, hb.trans hvn⟩

theorem proj_order {A : Nat → Nat → Bool} {v b : Nat} (h : ProjPlane A v b) :
    ∃ n, 2 ≤ n ∧ (∀ l, l < b → size A v l = n+1) ∧ (∀ p, p < v → deg A b p = n+1) ∧
      v = n * n + n + 1 ∧ b = n * n + n + 1 := by
  obtain ⟨w, x, y, z, Q⟩ := h.quad
  obtain ⟨l0, hl0, ⟨lw, lx⟩, _⟩ := h.join w x Q.hw Q.hx Q.wx
  obtain ⟨k, hk, ⟨ky, kz⟩, _⟩ := h.join y z Q.hy Q.hz Q.yz

  have hlk : l0 ≠ k := fun e => Q.wxy l0 hl0 ⟨lw, lx, by rw [e]; exact ky⟩
  obtain ⟨e, he, ⟨el, ek⟩, _⟩ := h.cross l0 k hl0 hk hlk
  have ew : e ≠ w := fun e' => Q.wyz k hk ⟨by rw [← e']; exact ek, ky, kz⟩
  have ex : e ≠ x := fun e' => Q.xyz k hk ⟨by rw [← e']; exact ek, ky, kz⟩
  have h3 : 3 ≤ size A v l0 := three_le_cnt Q.hw Q.hx he lw lx el (fun e => Q.wx e.symm) ew ex
  obtain ⟨n, hn⟩ : ∃ n, size A v l0 = n + 1 :=
    ⟨size A v l0 - 1, (Nat.sub_one_add_one_eq_of_pos (Nat.lt_of_lt_of_le (Nat.succ_pos 2) h3)).symm⟩
  have hsize : ∀ l, l < b → size A v l = n+1 := by
    intro l hl
    obtain ⟨p, hp, h1, h2⟩ := point_off_two_lines h hl hl0
    rw [size_eq_deg h hp hl h1, ← size_eq_deg h hp hl0 h2, hn]
  have hdeg : ∀ p, p < v → deg A b p = n+1 := by
    intro p hp
    obtain ⟨l, hl, h1⟩ := line_off_point h hp
    rw [← size_eq_deg h hp hl h1, hsize l hl]
  have hn2 : 2 ≤ n := by rw [hn] at h3; exact Nat.le_of_succ_le_succ h3
  have hB : IsBIBD A v b (n+1) (n+1) 1 :=
    { size_eq := hsize, joint_eq := fun p q hp hq hne => h.joint_one hp hq hne, deg_eq := hdeg }
  have hc := plane_counts hB (Nat.lt_of_le_of_lt (Nat.zero_le w) Q.hw)
  exact ⟨n, hn2, hsize, hdeg, hc.1, hc.2⟩

theorem proj_of_design {A : Nat → Nat → Bool} {n b : Nat} (hn : 2 ≤ n)
    (h : Is2Design A (n*n+n+1) b (n+1) 1) :
    b = n*n+n+1 ∧ ProjPlane A (n*n+n+1) b := by
  have hv : 0 < n*n+n+1 := Nat.succ_pos _
  have hk : 2 ≤ n+1 := Nat.le_succ_of_le hn
  have hn0 : 0 < n := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hn
  have hB := h.toBIBD hk hv
  have hr : deg A b 0 = n+1 := by
    have h1 := lam_pred_eq hB hv
    have h2 : (n+1) * n = deg A b 0 * n :=
      (Nat.add_one_mul n n).trans ((Nat.one_mul _).symm.trans h1)
    exact Nat.le_antisymm (Nat.le_of_mul_le_mul_right (Nat.le_of_eq h2.symm) hn0)
      (Nat.le_of_mul_le_mul_right (Nat.le_of_eq h2) hn0)
  rw [hr] at hB
  have hb := (plane_counts hB hv).2
  refine ⟨hb, ?_⟩
  subst hb
  have hmeet : ∀ l m, l < n*n+n+1 → m < n*n+n+1 → l ≠ m → meet A (n*n+n+1) l m = 1 :=
    fun l m hl hm hne => ryser h hk hl hm hne
  refine ⟨fun p q hp hq hne => joint_eq_one_iff.1 (h.joint_eq p q hp hq hne),
    fun l m hl hm hne => joint_eq_one_iff (A := tr A).1 (hmeet l m hl hm hne), ?_⟩

  have hnn : 0 < n*n+n := Nat.add_pos_right _ hn0
  have h0 : 0 < n*n+n+1 := hv
  have h1 : 1 < n*n+n+1 := Nat.succ_lt_succ hnn
  have h01 : (0:Nat) ≠ 1 := Nat.zero_ne_one
  obtain ⟨x, hx, ⟨x0, x1⟩, _⟩ :=
    joint_eq_one_iff (A := tr A).1 (hmeet 0 1 h0 h1 h01)
  have s0 : 3 ≤ size A (n*n+n+1) 0 := by rw [h.size_eq 0 h0]; exact Nat.succ_le_succ hn
  have s1 : 3 ≤ size A (n*n+n+1) 1 := by rw [h.size_eq 1 h1]; exact Nat.succ_le_succ hn
  obtain ⟨p, hp, p0, px⟩ := exists_avoid1 (Nat.le_of_succ_le s0) x
  obtain ⟨q, hq, q0, qx, qp⟩ := exists_avoid2 s0 x p
  obtain ⟨r, hr', r1, rx⟩ := exists_avoid1 (Nat.le_of_succ_le s1) x
  obtain ⟨s, hs, s1', sx, sr⟩ := exists_avoid2 s1 x r

  have only : ∀ t, t < n*n+n+1 → A t 0 = true → A t 1 = true → t = x :=
    fun t ht t0 t1 => point_unique (hmeet 0 1 h0 h1 h01) ht hx t0 t1 x0 x1
  have cross0 : ∀ t u c, t < n*n+n+1 → u < n*n+n+1 → c < n*n+n+1 → A t 0 = true → A u 0 = true →
      t ≠ u → A c 1 = true → c ≠ x → NonCollinear A (n*n+n+1) t u c := by
    intro t u c ht hu hc t0 u0 htu c1 hcx l hl ⟨a1, a2, a3⟩
    have e : l = 0 := line_unique (h.joint_eq t u ht hu htu) hl h0 a1 a2 t0 u0
    rw [e] at a3; exact hcx (only c hc a3 c1)
  have cross1 : ∀ t u c, t < n*n+n+1 → u < n*n+n+1 → c < n*n+n+1 → A t 1 = true → A u 1 = true →
      t ≠ u → A c 0 = true → c ≠ x → NonCollinear A (n*n+n+1) c t u := by
    intro t u c ht hu hc t1 u1 htu c0 hcx l hl ⟨a3, a1, a2⟩
    have e : l = 1 := line_unique (h.joint_eq t u ht hu htu) hl h1 a1 a2 t1 u1
    rw [e] at a3; exact hcx (only c hc c0 a3)
  have sep : ∀ t c, t < n*n+n+1 → A t 0 = true → A c 1 = true → t ≠ x → t ≠ c :=
    fun t c ht t0 c1 htx e => htx (only t ht t0 (by rw [e]; exact c1))
  exact ⟨p, q, r, s, ⟨hp, hq, hr', hs, fun e => qp e.symm, sep p r hp p0 r1 px,
    sep p s hp p0 s1' px, sep q r hq q0 r1 qx, sep q s hq q0 s1' qx, fun e => sr e.symm,
    cross0 p q r hp hq hr' p0 q0 (fun e => qp e.symm) r1 rx,
    cross0 p q s hp hq hs p0 q0 (fun e => qp e.symm) s1' sx,
    cross1 r s p hr' hs hp r1 s1' (fun e => sr e.symm) p0 px,
    cross1 r s q hr' hs hq r1 s1' (fun e => sr e.symm) q0 qx⟩⟩

theorem proj_iff_design {A : Nat → Nat → Bool} {v b : Nat} :
    ProjPlane A v b ↔ ∃ n, 2 ≤ n ∧ v = n*n+n+1 ∧ Is2Design A v b (n+1) 1 := by
  constructor
  · intro h
    obtain ⟨n, hn, hs, _, hv, _⟩ := proj_order h
    exact ⟨n, hn, hv, ⟨hs, fun p q hp hq hne => h.joint_one hp hq hne⟩⟩
  · intro ⟨n, hn, hv, h⟩
    subst hv; exact (proj_of_design hn h).2

end DesignKit
