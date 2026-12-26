import DesignKit.Affine
set_option genInjectivity false
set_option genCtorIdx false
namespace DesignKit

noncomputable def allB : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, f => allB n f && f n

theorem allB_spec {n : Nat} {f : Nat → Bool} (h : allB n f = true) :
    ∀ i, i < n → f i = true := by
  induction n with
  | zero => exact fun i hi => absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    intro i hi
    have h' : (allB n f && f n) = true := h
    cases Nat.lt_succ_iff_lt_or_eq.1 hi with
    | inl hlt => exact ih (band_left h') i hlt
    | inr heq => rw [heq]; exact band_right h'

noncomputable def designB (A : Nat → Nat → Bool) (v b k lam : Nat) : Bool :=
  allB b (fun j => Nat.beq (size A v j) k) &&
  allB v (fun p => allB v (fun q => Nat.beq p q || Nat.beq (joint A b p q) lam))

theorem designB_spec {A : Nat → Nat → Bool} {v b k lam : Nat} (h : designB A v b k lam = true) :
    Is2Design A v b k lam where
  size_eq j hj := nbeq_eq (allB_spec (band_left h) j hj)
  joint_eq p q hp hq hne := by
    have h1 := allB_spec (allB_spec (band_right h) p hp) q hq
    cases e : Nat.beq p q with
    | true => exact absurd (nbeq_eq e) hne
    | false => rw [e] at h1; exact nbeq_eq h1

theorem mod_add_mod {m : Nat} (hm : 0 < m) (a d : Nat) : (a % m + d) % m = (a + d) % m := by
  obtain ⟨q, hq⟩ := mod_spec a m
  obtain ⟨q', hq'⟩ := mod_spec (a % m + d) m
  have hlt := Nat.mod_lt (a % m + d) hm
  refine (mod_eq_of (q := q + q') ?_ hlt).symm
  rw [Nat.mul_add, Nat.add_assoc, ← hq', ← Nat.add_assoc, ← hq]

theorem mod_of_lt {a m : Nat} (h : a < m) : a % m = a :=
  mod_eq_of (q := 0) (by rw [Nat.mul_zero, Nat.zero_add]) h

theorem divGo_spec {y : Nat} (hy : 0 < y) : ∀ (fuel x : Nat) (h : x < fuel),
    ∃ r, r < y ∧ x = y * Nat.div.go y hy fuel x h + r
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | fuel+1, x, h => by
    show ∃ r, r < y ∧ x = y * (if h' : y ≤ x then
      Nat.div.go y hy fuel (x - y) (Nat.div_rec_fuel_lemma hy h' h) + 1 else 0) + r
    by_cases hyx : y ≤ x
    · rw [dite_eq_left hyx]
      obtain ⟨r, hr, e⟩ := divGo_spec hy fuel (x - y) (Nat.div_rec_fuel_lemma hy hyx h)
      refine ⟨r, hr, ?_⟩
      rw [Nat.mul_succ, Nat.add_right_comm, ← e, nsub_add_cancel hyx]
    · rw [dite_eq_right hyx]
      exact ⟨x, Nat.lt_of_not_le hyx, by rw [Nat.mul_zero, Nat.zero_add]⟩

theorem div_spec (a : Nat) {n : Nat} (hn : 0 < n) : ∃ r, r < n ∧ a = n * (a / n) + r := by
  show ∃ r, r < n ∧ a = n * Nat.div a n + r
  unfold Nat.div
  rw [dite_eq_left hn]; exact divGo_spec hn _ _ _

theorem div_eq_of {a n q r : Nat} (h : a = n * q + r) (hr : r < n) : a / n = q := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hr
  obtain ⟨r', hr', e⟩ := div_spec a hn
  exact (divmod_unique hr' hr (e.symm.trans h)).1

theorem S_rotate_lt {m c : Nat} (hc : c < m) (f : Nat → Int) :
    S m (fun x => f ((x + c) % m)) = S m f := by
  obtain ⟨e, he⟩ := Nat.le.dest (Nat.le_of_lt hc)
  subst he
  have e1 : S (c + e) (fun x => f ((x + c) % (c + e)))
      = S (e + c) (fun x => f ((x + c) % (c + e))) := by rw [Nat.add_comm c e]
  rw [e1, S_split, S_split c e f, zadd_comm]
  apply congr (congrArg _ _) _
  · apply S_congr
    intro i hi
    rw [mod_eq_of (n := c + e) (q := 1) (r := i) _ (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))]
    rw [Nat.mul_one, Nat.add_right_comm, Nat.add_comm e c]
  · apply S_congr
    intro i hi
    rw [Nat.add_comm i c, mod_of_lt (Nat.add_lt_add_left hi c)]

theorem S_rotate {m : Nat} (hm : 0 < m) (c : Nat) (f : Nat → Int) :
    S m (fun x => f ((c + x) % m)) = S m f := by
  rw [← S_rotate_lt (Nat.mod_lt c hm) f]
  exact S_congr (fun x _ => by rw [Nat.add_comm x, mod_add_mod hm])

theorem cnt_rotate {m : Nat} (hm : 0 < m) (c : Nat) (f : Nat → Bool) :
    cnt m (fun x => f ((c + x) % m)) = cnt m f := by
  apply zcast_inj; rw [cnt_S, cnt_S, S_rotate hm c (fun x => ind (f x))]

structure IsDiffSet (m : Nat) (D : Nat → Bool) (k lam : Nat) : Prop where
  size : cnt m D = k
  diff : ∀ d, 0 < d → d < m → cnt m (fun x => D x && D ((x + d) % m)) = lam

noncomputable def cyc (m : Nat) (D : Nat → Bool) : Nat → Nat → Bool := fun p j => D ((p + j) % m)

theorem diffset_design {m k lam : Nat} {D : Nat → Bool} (h : IsDiffSet m D k lam) :
    Is2Design (cyc m D) m m k lam where
  size_eq j hj := by
    have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le j) hj
    rw [← h.size, ← cnt_rotate hm j D]
    exact cnt_congr (fun p _ => by show D ((p + j) % m) = _; rw [Nat.add_comm])
  joint_eq := by
    have key : ∀ p q, q < m → p < q → joint (cyc m D) m p q = lam := by
      intro p q hq hpq
      have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le q) hq
      obtain ⟨d, hd⟩ := Nat.le.dest (Nat.le_of_lt hpq)
      have hd0 : 0 < d := Nat.lt_of_add_lt_add_left (n := p) (by rw [hd]; exact hpq)
      have hdm : d < m := Nat.lt_of_le_of_lt (by rw [← hd]; exact Nat.le_add_left d p) hq
      rw [← h.diff d hd0 hdm, ← cnt_rotate hm p (fun x => D x && D ((x + d) % m))]
      apply cnt_congr
      intro j _
      show (D ((p + j) % m) && D ((q + j) % m)) = (D ((p + j) % m) && D (((p + j) % m + d) % m))
      rw [mod_add_mod hm, ← hd, Nat.add_right_comm]
    intro p q hp hq hne
    cases Nat.lt_or_lt_of_ne hne with
    | inl hlt => exact key p q hq hlt
    | inr hgt => rw [joint_comm]; exact key q p hp hgt

noncomputable def diffsetB (m : Nat) (D : Nat → Bool) (k lam : Nat) : Bool :=
  Nat.beq (cnt m D) k &&
  allB m (fun d => Nat.beq d 0 || Nat.beq (cnt m (fun x => D x && D ((x + d) % m))) lam)

theorem diffsetB_spec {m k lam : Nat} {D : Nat → Bool} (h : diffsetB m D k lam = true) :
    IsDiffSet m D k lam where
  size := nbeq_eq (band_left h)
  diff d hd0 hd := by
    have h1 := allB_spec (band_right h) d hd
    cases e : Nat.beq d 0 with
    | true => rw [nbeq_eq e] at hd0; exact absurd hd0 (Nat.lt_irrefl 0)
    | false => rw [e] at h1; exact nbeq_eq h1

def fanoSet : Nat → Bool := fun x => Nat.beq x 0 || Nat.beq x 1 || Nat.beq x 3

def pg3Set : Nat → Bool := fun x => Nat.beq x 0 || Nat.beq x 1 || Nat.beq x 3 || Nat.beq x 9

noncomputable def fano : Nat → Nat → Bool := cyc 7 fanoSet

noncomputable def pg3 : Nat → Nat → Bool := cyc 13 pg3Set

theorem fano_design : Is2Design fano 7 7 3 1 := diffset_design (diffsetB_spec rfl)
theorem pg3_design : Is2Design pg3 13 13 4 1 := diffset_design (diffsetB_spec rfl)

theorem fano_plane : ProjPlane fano 7 7 := (proj_of_design (n := 2) (by decide) fano_design).2

theorem pg3_plane : ProjPlane pg3 13 13 := (proj_of_design (n := 3) (by decide) pg3_design).2

theorem fano_dual_direct : Is2Design (tr fano) 7 7 3 1 := designB_spec rfl
theorem pg3_dual_direct : Is2Design (tr pg3) 13 13 4 1 := designB_spec rfl

theorem ag2_plane : AffPlane (residual fano 7 0) 4 6 :=
  proj_delete_line (n := 2) fano_plane (Nat.succ_pos 6)
theorem ag3_plane : AffPlane (residual pg3 13 0) 9 12 :=
  proj_delete_line (n := 3) pg3_plane (Nat.succ_pos 12)

theorem fano_sts : IsSTS fano 7 7 := fano_design
theorem ag3_sts : IsSTS (residual pg3 13 0) 9 12 :=
  residual_design pg3_design (by decide) (Nat.succ_pos 12)

def pg4Set : Nat → Bool := fun x =>
  Nat.beq x 0 || Nat.beq x 1 || Nat.beq x 4 || Nat.beq x 14 || Nat.beq x 16
theorem pg4_design : Is2Design (cyc 21 pg4Set) 21 21 5 1 := diffset_design (diffsetB_spec rfl)
theorem pg4_plane : ProjPlane (cyc 21 pg4Set) 21 21 :=
  (proj_of_design (n := 4) (by decide) pg4_design).2

def IsPrime (q : Nat) : Prop := 2 ≤ q ∧ ∀ d, d ∣ q → d = 1 ∨ d = q

theorem prime_not_dvd_mul {q a : Nat} (hq : IsPrime q) (ha : 0 < a) (haq : a < q) :
    ∀ n b, b < n → 0 < b → b < q → ¬ q ∣ a * b
  | 0, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n+1, b, hbn, hb, hbq => by
    intro ⟨c, hc⟩

    obtain ⟨s, hs⟩ := mod_spec q b
    have ht : q % b < b := Nat.mod_lt q hb
    generalize q % b = t at hs ht
    have h1 : a * t + q * (c * s) = q * a := by
      rw [← nmul_assoc, ← hc]
      have e : a * t + a * b * s = a * (b * s + t) := by
        rw [Nat.mul_add, nmul_assoc, Nat.add_comm]
      rw [e, ← hs, Nat.mul_comm]
    cases Nat.eq_zero_or_pos t with
    | inl h0 =>

      rw [h0, Nat.add_zero] at hs
      cases hq.2 b ⟨s, hs⟩ with
      | inl hb1 =>
        rw [hb1, Nat.mul_one] at hc
        exact Nat.not_dvd_of_pos_of_lt ha haq ⟨c, hc⟩
      | inr hbq' => exact Nat.ne_of_lt hbq hbq'
    | inr hpos =>
      have hle : c * s ≤ a := by
        apply Nat.le_of_mul_le_mul_left (c := q) _ (Nat.lt_trans hb hbq)
        rw [← h1]; exact Nat.le_add_left _ _
      obtain ⟨u, hu⟩ := Nat.le.dest hle
      have h2 : a * t = q * u := by
        rw [← hu, Nat.mul_add, Nat.add_comm] at h1
        rw [hu] at h1; exact nadd_left_cancel h1
      exact prime_not_dvd_mul hq ha haq n t (Nat.lt_of_lt_of_le ht (Nat.le_of_lt_succ hbn)) hpos
        (Nat.lt_trans ht hbq) ⟨u, h2⟩

theorem linear_solution {q : Nat} (hq : IsPrime q) {d a t : Nat} (hd : 0 < d) (hdq : d < q)
    (ht : t < q) : cnt q (fun m => Nat.beq t ((a + m * d) % q)) = 1 := by
  have hq0 : 0 < q := Nat.lt_trans hd hdq
  refine all_one_of_sum (f := fun t => cnt q (fun m => Nat.beq t ((a + m * d) % q))) ?_ ?_ t ht
  ·
    intro t _
    apply Nat.le_of_not_lt
    intro h2
    obtain ⟨m, hm, em, _⟩ := exists_avoid1 h2 0
    obtain ⟨m', hm', em', hne⟩ := exists_avoid1 h2 m
    have key : ∀ m m', m' < q → m < m' → Nat.beq t ((a + m * d) % q) = true →
        Nat.beq t ((a + m' * d) % q) = true → False := by
      intro m m' hm' hlt e e'
      obtain ⟨s, hs⟩ := Nat.le.dest (Nat.le_of_lt hlt)
      have hs0 : 0 < s := Nat.lt_of_add_lt_add_left (n := m) (by rw [hs]; exact hlt)
      have hsq : s < q := Nat.lt_of_le_of_lt (by rw [← hs]; exact Nat.le_add_left s m) hm'
      obtain ⟨u, hu⟩ := mod_spec (a + m * d) q
      obtain ⟨w, hw⟩ := mod_spec (a + m' * d) q
      rw [← nbeq_eq e] at hu
      rw [← nbeq_eq e'] at hw
      have h1 : q * u + d * s = q * w := by
        apply nadd_right_cancel (c := t)
        rw [← hw, Nat.add_right_comm, ← hu, ← hs, nadd_mul, Nat.add_assoc, Nat.mul_comm s d]
      have hle : u ≤ w := by
        apply Nat.le_of_mul_le_mul_left (c := q) _ hq0
        rw [← h1]; exact Nat.le_add_right _ _
      obtain ⟨z, hz⟩ := Nat.le.dest hle
      rw [← hz, Nat.mul_add] at h1
      exact prime_not_dvd_mul hq hd hdq (s+1) s (Nat.lt_succ_self s) hs0 hsq
        ⟨z, nadd_left_cancel h1⟩
    cases Nat.lt_or_lt_of_ne hne with
    | inl hlt => exact key m' m hm hlt em' em
    | inr hgt => exact key m m' hm' hgt em em'
  ·
    have e : S q (fun t => (cnt q (fun m => Nat.beq t ((a + m * d) % q)) : Int))
        = S q (fun m => S q (fun t => ind (Nat.beq ((a + m * d) % q) t))) := by
      rw [S_congr (fun t _ => cnt_S q _), S_swap]
      apply S_congr
      intro m _
      apply S_congr
      intro t _
      cases e : Nat.beq t ((a + m * d) % q) with
      | true => rw [← nbeq_eq e, nbeq_refl]
      | false =>
        cases e' : Nat.beq ((a + m * d) % q) t with
        | true => rw [nbeq_eq e', nbeq_refl] at e; exact nomatch e
        | false => rfl
    rw [e, S_congr (fun m _ => S_beq_one (Nat.mod_lt _ hq0)), S_const, zmul_one]

noncomputable def ag (q : Nat) : Nat → Nat → Bool := fun p l =>
  if l < q*q then Nat.beq (p % q) ((l / q * (p / q) + l % q) % q) else Nat.beq (p / q) (l - q*q)

theorem pair_lt {q x y : Nat} (hx : x < q) (hy : y < q) : q * x + y < q * q :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hy _) (Nat.mul_le_mul_left q hx)

theorem ag_line {q m c x y : Nat} (hm : m < q) (hc : c < q) (hy : y < q) :
    ag q (q*x+y) (q*m+c) = Nat.beq y ((m*x+c) % q) := by
  refine (ite_eq_left (pair_lt hm hc)).trans ?_
  rw [mod_eq_of (n := q) (q := x) rfl hy, div_eq_of (n := q) (q := x) rfl hy,
    mod_eq_of (n := q) (q := m) rfl hc, div_eq_of (n := q) (q := m) rfl hc]

theorem ag_vert {q c x y : Nat} (hy : y < q) : ag q (q*x+y) (q*q+c) = Nat.beq x c := by
  refine (ite_eq_right (Nat.not_lt_of_le (Nat.le_add_right _ _))).trans ?_
  rw [div_eq_of (n := q) (q := x) rfl hy, nadd_sub_cancel_left]

theorem S_prod (q a : Nat) (f : Nat → Int) :
    S (q * a) f = S a (fun x => S q (fun y => f (q * x + y))) := by
  induction a with
  | zero => rfl
  | succ a ih => rw [Nat.mul_succ, S_split, ih]; rfl

theorem coords {q p : Nat} (hp : p < q * q) : ∃ x y, x < q ∧ y < q ∧ p = q * x + y := by
  have hq : 0 < q := by
    cases Nat.eq_zero_or_pos q with
    | inl h => rw [h] at hp; exact absurd hp (Nat.not_lt_zero _)
    | inr h => exact h
  obtain ⟨x, hx⟩ := mod_spec p q
  refine ⟨x, p % q, ?_, Nat.mod_lt p hq, hx⟩
  apply Nat.lt_of_not_le
  intro hle
  have h1 : q * q ≤ p := by
    rw [hx]; exact Nat.le_trans (Nat.mul_le_mul_left q hle) (Nat.le_add_right _ _)
  exact Nat.not_lt_of_le h1 hp

theorem ag_design {q : Nat} (hq : IsPrime q) : Is2Design (ag q) (q*q) (q*q+q) q 1 := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hq.1
  constructor
  ·
    intro l hl
    apply zcast_inj
    rw [size_S, S_prod]
    by_cases hlq : l < q*q
    · obtain ⟨m, c, hm, hc, rfl⟩ := coords hlq
      have e : ∀ x, x < q → S q (fun y => ind (ag q (q*x+y) (q*m+c))) = 1 := by
        intro x _
        rw [← S_beq_one (Nat.mod_lt (m*x+c) hq0)]
        apply S_congr
        intro y hy
        rw [ag_line hm hc hy]
        cases e : Nat.beq y ((m*x+c) % q) with
        | true => rw [← nbeq_eq e, nbeq_refl]
        | false =>
          cases e' : Nat.beq ((m*x+c) % q) y with
          | true => rw [nbeq_eq e', nbeq_refl] at e; exact nomatch e
          | false => rfl
      rw [S_congr e, S_const, zmul_one]
    · obtain ⟨c, rfl⟩ := Nat.le.dest (Nat.le_of_not_lt hlq)
      have hc : c < q := Nat.lt_of_add_lt_add_left hl
      have e : ∀ x, x < q → S q (fun y => ind (ag q (q*x+y) (q*q+c)))
          = dl c x * (q : Int) := by
        intro x _
        rw [S_congr (g := fun _ => ind (Nat.beq x c)) (fun y hy => by rw [ag_vert hy]), S_const]
        by_cases e : c = x
        · rw [e, nbeq_refl, dl_self, zmul_comm]; rfl
        · rw [dl_ne e]
          cases h : Nat.beq x c with
          | true => exact absurd (nbeq_eq h).symm e
          | false => exact zmul_comm _ _
      rw [S_congr e, S_dl hc (fun _ => (q : Int))]
  ·
    have key : ∀ x1 y1 x2 y2, x1 < q → y1 < q → x2 < q → y2 < q → x1 < x2 →
        joint (ag q) (q*q+q) (q*x1+y1) (q*x2+y2) = 1 := by
      intro x1 y1 x2 y2 hx1 hy1 hx2 hy2 hlt
      obtain ⟨d, hd⟩ := Nat.le.dest (Nat.le_of_lt hlt)
      have hd0 : 0 < d := Nat.lt_of_add_lt_add_left (n := x1) (by rw [hd]; exact hlt)
      have hdq : d < q := Nat.lt_of_le_of_lt (by rw [← hd]; exact Nat.le_add_left d x1) hx2
      apply zcast_inj
      rw [joint_S, S_split, S_prod]
      have e2 : S q (fun c => ind (ag q (q*x1+y1) (q*q+c)) * ind (ag q (q*x2+y2) (q*q+c))) = 0 := by
        apply S_eq_zero
        intro c _
        rw [ag_vert hy1, ag_vert hy2]
        cases h1 : Nat.beq x1 c with
        | false => exact zzero_mul _
        | true =>
          cases h2 : Nat.beq x2 c with
          | false => rfl
          | true => exact absurd ((nbeq_eq h1).trans (nbeq_eq h2).symm) (Nat.ne_of_lt hlt)

      have e1 : ∀ m, m < q → S q (fun c => ind (ag q (q*x1+y1) (q*m+c))
          * ind (ag q (q*x2+y2) (q*m+c))) = ind (Nat.beq y2 ((y1 + m*d) % q)) := by
        intro m hm
        rw [← S_beq hy1 (fun t => ind (Nat.beq y2 ((t + m*d) % q))),
          ← S_rotate hq0 (m*x1) (fun t => ind (Nat.beq y1 t) * ind (Nat.beq y2 ((t + m*d) % q)))]
        apply S_congr
        intro c hc
        rw [ag_line hm hc hy1, ag_line hm hc hy2, mod_add_mod hq0, ← hd, Nat.mul_add,
          Nat.add_right_comm (m*x1)]
      rw [S_congr e1, e2, zadd_zero, ← cnt_S, linear_solution hq hd0 hdq hy2]
    intro p p' hp hp' hne
    obtain ⟨x1, y1, hx1, hy1, rfl⟩ := coords hp
    obtain ⟨x2, y2, hx2, hy2, rfl⟩ := coords hp'
    cases Nat.lt_trichotomy x1 x2 with
    | inl hlt => exact key x1 y1 x2 y2 hx1 hy1 hx2 hy2 hlt
    | inr hr =>
      cases hr with
      | inr hgt => rw [joint_comm]; exact key x2 y2 x1 y1 hx2 hy2 hx1 hy1 hgt
      | inl heq =>

        subst heq
        have hy : y1 ≠ y2 := fun e => hne (by rw [e])
        apply zcast_inj
        rw [joint_S, S_split, S_prod]
        have e1 : S q (fun m => S q (fun c => ind (ag q (q*x1+y1) (q*m+c))
            * ind (ag q (q*x1+y2) (q*m+c)))) = 0 := by
          apply S_eq_zero
          intro m hm
          apply S_eq_zero
          intro c hc
          rw [ag_line hm hc hy1, ag_line hm hc hy2]
          cases h1 : Nat.beq y1 ((m*x1+c) % q) with
          | false => exact zzero_mul _
          | true =>
            cases h2 : Nat.beq y2 ((m*x1+c) % q) with
            | false => rfl
            | true => exact absurd ((nbeq_eq h1).trans (nbeq_eq h2).symm) hy
        rw [e1, zzero_add]
        show _ = (1 : Int)
        rw [← S_beq_one hx1]
        apply S_congr
        intro c _
        rw [ag_vert hy1, ag_vert hy2, ind_mul_self]

theorem ag_plane {q : Nat} (hq : IsPrime q) : AffPlane (ag q) (q*q) (q*q+q) :=
  (aff_of_design hq.1 (ag_design hq)).2

theorem pg_plane {q : Nat} (hq : IsPrime q) :
    ProjPlane (completion (ag q) q) (q*q+q+1) (q*q+q+1) := aff_completion (ag_plane hq)

theorem fisher_tight {q : Nat} (hq : IsPrime q) :
    ∃ A, Is2Design A (q*q+q+1) (q*q+q+1) (q+1) 1 := by
  obtain ⟨n, _, hs, _, hv, _⟩ := proj_order (pg_plane hq)
  have e : q = n := order_inj (Nat.succ.inj hv)
  subst e
  exact ⟨_, hs, fun p r hp hr hne => (pg_plane hq).joint_one hp hr hne⟩

noncomputable def fact : Nat → Nat
  | 0 => 1
  | n+1 => fact n * (n+1)

theorem fact_pos : ∀ n, 0 < fact n
  | 0 => Nat.succ_pos 0
  | n+1 => Nat.mul_pos (fact_pos n) (Nat.succ_pos n)

theorem dvd_fact {d : Nat} (hd : 0 < d) : ∀ n, d ≤ n → d ∣ fact n
  | 0, h => absurd hd (Nat.not_lt_of_le h)
  | n+1, h => by
    cases Nat.lt_or_eq_of_le h with
    | inl hlt =>
      obtain ⟨c, hc⟩ := dvd_fact hd n (Nat.le_of_lt_succ hlt)
      exact ⟨c * (n+1), by show fact n * (n+1) = _; rw [hc, nmul_assoc]⟩
    | inr heq => exact ⟨fact n, by rw [heq]; exact Nat.mul_comm _ _⟩

theorem exists_prime_dvd : ∀ n m, m < n → 2 ≤ m → ∃ q, IsPrime q ∧ q ∣ m
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n+1, m, hmn, hm => by
    cases search m (fun d => Nat.ble 2 d && Nat.beq (m % d) 0) with
    | inl hex =>
      obtain ⟨d, hdm, hf⟩ := hex
      obtain ⟨q, hq, c, hc⟩ := exists_prime_dvd n d
        (Nat.lt_of_lt_of_le hdm (Nat.le_of_lt_succ hmn)) (Nat.le_of_ble_eq_true (band_left hf))
      obtain ⟨e, he⟩ := mod_spec m d
      rw [nbeq_eq (band_right hf), Nat.add_zero] at he
      exact ⟨q, hq, c * e, by rw [he, ← nmul_assoc, ← hc]⟩
    | inr hall =>
      refine ⟨m, ⟨hm, fun d ⟨c, hc⟩ => ?_⟩, ⟨1, (Nat.mul_one m).symm⟩⟩
      have hm0 : 0 < m := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hm
      have hd0 : 0 < d := by
        cases Nat.eq_zero_or_pos d with
        | inl h => rw [h, Nat.zero_mul] at hc; rw [hc] at hm0; exact absurd hm0 (Nat.lt_irrefl 0)
        | inr h => exact h
      have hc0 : 0 < c := by
        cases Nat.eq_zero_or_pos c with
        | inl h => rw [h, Nat.mul_zero] at hc; rw [hc] at hm0; exact absurd hm0 (Nat.lt_irrefl 0)
        | inr h => exact h
      have hdm : d ≤ m := by rw [hc]; exact Nat.le_mul_of_pos_right d hc0
      cases Nat.lt_or_eq_of_le hdm with
      | inr e => exact Or.inr e
      | inl hlt =>
        cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hd0) with
        | inr e => exact Or.inl e.symm
        | inl h2 =>
          have h3 : (Nat.ble 2 d && Nat.beq (m % d) 0) = false := hall d hlt
          have h4 : m % d = 0 := mod_eq_of (q := c) (by rw [Nat.add_zero]; exact hc) hd0
          rw [Nat.ble_eq_true_of_le h2, h4] at h3; exact nomatch h3

theorem primes_unbounded (N : Nat) : ∃ q, N < q ∧ IsPrime q := by
  obtain ⟨q, hq, c, hc⟩ := exists_prime_dvd (fact N + 1 + 1) (fact N + 1) (Nat.lt_succ_self _)
    (Nat.succ_le_succ (fact_pos N))
  refine ⟨q, Nat.lt_of_not_le (fun hle => ?_), hq⟩
  obtain ⟨a, ha⟩ := dvd_fact (Nat.lt_of_lt_of_le (Nat.succ_pos 1) hq.1) N hle
  rw [ha] at hc
  exact nomatch (divmod_unique (n := q) (r := 1) (r' := 0) hq.1
    (Nat.lt_of_lt_of_le (Nat.succ_pos 1) hq.1) hc).2

theorem planes_unbounded (N : Nat) :
    ∃ q, N < q ∧ ∃ A, ProjPlane A (q*q+q+1) (q*q+q+1) := by
  obtain ⟨q, hN, hq⟩ := primes_unbounded N
  exact ⟨q, hN, _, pg_plane hq⟩

noncomputable def primeB (q : Nat) : Bool :=
  Nat.ble 2 q && allB q (fun d => Nat.beq d 0 || Nat.beq d 1 || !(Nat.beq (q % d) 0))

theorem primeB_spec {q : Nat} (h : primeB q = true) : IsPrime q := by
  have h2 : 2 ≤ q := Nat.le_of_ble_eq_true (band_left h)
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (Nat.succ_pos 1) h2
  refine ⟨h2, fun d ⟨c, hc⟩ => ?_⟩
  cases Nat.lt_or_ge d q with
  | inr hge =>
    refine Or.inr (Nat.le_antisymm ?_ hge)
    have hc0 : 0 < c := by
      cases Nat.eq_zero_or_pos c with
      | inl h => rw [h, Nat.mul_zero] at hc; rw [hc] at hq0; exact absurd hq0 (Nat.lt_irrefl 0)
      | inr h => exact h
    rw [hc]; exact Nat.le_mul_of_pos_right d hc0
  | inl hlt =>
    have h1 := allB_spec (band_right h) d hlt
    cases e0 : Nat.beq d 0 with
    | true =>
      rw [nbeq_eq e0, Nat.zero_mul] at hc; rw [hc] at hq0; exact absurd hq0 (Nat.lt_irrefl 0)
    | false =>
      cases e1 : Nat.beq d 1 with
      | true => exact Or.inl (nbeq_eq e1)
      | false =>
        exfalso
        have hd0 : 0 < d := Nat.pos_of_ne_zero (fun e => by rw [e] at e0; exact nomatch e0)
        have h4 : q % d = 0 := mod_eq_of (q := c) (by rw [Nat.add_zero]; exact hc) hd0
        rw [e0, e1, h4] at h1; exact nomatch h1

theorem pg5_plane : ProjPlane (completion (ag 5) 5) 31 31 := pg_plane (primeB_spec rfl)
theorem pg7_plane : ProjPlane (completion (ag 7) 7) 57 57 := pg_plane (primeB_spec rfl)

end DesignKit
