import DesignKit.Tools
set_option genInjectivity false
set_option genCtorIdx false
namespace DesignKit

theorem zabs (a : Int) : ∃ m : Nat, a * a = ((m * m : Nat) : Int) := by
  cases zsign_cases a with
  | inl h => obtain ⟨n, hn⟩ := h; exact ⟨n, by rw [hn]; rfl⟩
  | inr h =>
    obtain ⟨n, hn⟩ := h
    exact ⟨n, by rw [hn]; exact ring1 (Int.ofNat n) (fun x => -x * -x) (fun x => x * x) rfl⟩

theorem mul_self_eq_zero {m : Nat} (h : m * m = 0) : m = 0 :=
  (Nat.mul_eq_zero.1 h).elim id id

theorem dvd_of_add {q a b : Nat} (h : q ∣ a + b) (ha : q ∣ a) : q ∣ b := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨d, hd⟩ := ha
  cases Nat.le_total d c with
  | inl hdc =>
    obtain ⟨e, he⟩ := Nat.le.dest hdc
    refine ⟨e, ?_⟩
    rw [hd, ← he, Nat.mul_add] at hc
    exact nadd_left_cancel hc
  | inr hcd =>
    refine ⟨0, ?_⟩
    have h1 : a + b ≤ a := by rw [hc]; conv => rhs; rw [hd]
                              exact Nat.mul_le_mul (Nat.le_refl q) hcd
    have h2 : b ≤ 0 := Nat.le_of_not_lt (fun hb =>
      Nat.not_lt_of_le h1 (Nat.lt_add_of_pos_right hb))
    exact Nat.le_antisymm h2 (Nat.zero_le _)

theorem dvd_add' {q a b : Nat} (ha : q ∣ a) (hb : q ∣ b) : q ∣ a + b := by
  obtain ⟨c, hc⟩ := ha
  obtain ⟨d, hd⟩ := hb
  exact ⟨c + d, by rw [hc, hd, Nat.mul_add]⟩

theorem dvd_mul_right' {q a : Nat} (h : q ∣ a) (b : Nat) : q ∣ a * b := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c * b, by rw [hc, nmul_assoc]⟩

theorem dvd_mul_left' {q b : Nat} (a : Nat) (h : q ∣ b) : q ∣ a * b := by
  rw [Nat.mul_comm]; exact dvd_mul_right' h a

theorem prime_dvd_mul {q a b : Nat} (hq : IsPrime q) (h : q ∣ a * b) : q ∣ a ∨ q ∣ b := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hq.1
  obtain ⟨c, hc⟩ := mod_spec a q
  obtain ⟨d, hd⟩ := mod_spec b q
  have ha : a % q < q := Nat.mod_lt a hq0
  have hb : b % q < q := Nat.mod_lt b hq0
  generalize a % q = r at hc ha
  generalize b % q = s at hd hb
  cases Nat.eq_zero_or_pos r with
  | inl h0 => exact Or.inl ⟨c, by rw [hc, h0]; rfl⟩
  | inr hr =>
    cases Nat.eq_zero_or_pos s with
    | inl h0 => exact Or.inr ⟨d, by rw [hd, h0]; rfl⟩
    | inr hs =>
      have e : a * b = q * (c * b + r * d) + r * s := by
        have e1 : a * b = q * (c * b) + r * b := by
          conv => lhs; rw [hc]
          rw [nadd_mul, nmul_assoc]
        have e2 : r * b = q * (r * d) + r * s := by
          conv => lhs; rw [hd]
          rw [Nat.mul_add, ← nmul_assoc, Nat.mul_comm r q, nmul_assoc]
        rw [e1, e2, ← Nat.add_assoc, Nat.mul_add]
      rw [e] at h
      exact absurd (dvd_of_add h ⟨_, rfl⟩) (prime_not_dvd_mul hq hr ha (s+1) s (Nat.lt_succ_self s) hs hb)

theorem lt_diff {i j : Nat} (h : i < j) : ∃ d, 0 < d ∧ j = i + d := by
  obtain ⟨d, hd⟩ := Nat.le.dest h
  exact ⟨d+1, Nat.succ_pos d, by rw [← hd]; exact Nat.succ_add i d⟩

theorem sq_of_sq_mul : ∀ (N c : Nat), c < N → 0 < c → ∀ n d, d * d = c * c * n → ∃ e, n = e * e
  | 0, _, h, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | N+1, c, hN, hc, n, d, h => by
    obtain ⟨r, hr, hd⟩ := div_spec d hc
    generalize d / c = q at hd
    have hZ : (d:Int) * d = (c:Int) * c * n := zcast_eq h
    have hdZ : (d:Int) = (c:Int) * q + r := zcast_eq hd
    cases Nat.eq_zero_or_pos r with
    | inl h0 =>
      refine ⟨q, ?_⟩
      apply zcast_inj
      apply zmul_left_cancel (zmul_ne_zero (zcast_ne_zero hc) (zcast_ne_zero hc))
      rw [← hZ, hdZ, h0]
      exact ring2 (c:Int) (q:Int) (fun c q => (c * q + 0) * (c * q + 0)) (fun c q => c * c * (q * q)) rfl
    | inr hpos =>
      obtain ⟨d', hd'⟩ := zabs ((n:Int) * c - q * d)
      apply sq_of_sq_mul N r (lt_pred_of hr hN) hpos n d'
      apply zcast_inj
      rw [← hd']
      show ((n:Int) * c - q * d) * ((n:Int) * c - q * d) = (r:Int) * r * n
      have hrZ : (r:Int) = d - c * q := by
        rw [hdZ]; exact ring3 (c:Int) (q:Int) (r:Int) (fun _ _ r => r) (fun c q r => c * q + r - c * q) rfl
      rw [hrZ]
      exact lc1 hZ ((q:Int) * q - n) (ring4 (c:Int) (q:Int) (d:Int) (n:Int)
        (fun c q d n => (n * c - q * d) * (n * c - q * d) - (d - c * q) * (d - c * q) * n)
        (fun c q d n => (q * q - n) * (d * d - c * c * n)) rfl)

theorem euler_four_square (a b c d x y z w : Int) :
    (a*a + b*b + c*c + d*d) * (x*x + y*y + z*z + w*w)
      = (a*x + b*y + c*z + d*w) * (a*x + b*y + c*z + d*w)
        + (a*y - b*x + c*w - d*z) * (a*y - b*x + c*w - d*z)
        + (a*z - b*w - c*x + d*y) * (a*z - b*w - c*x + d*y)
        + (a*w + b*z - c*y - d*x) * (a*w + b*z - c*y - d*x) :=
  ring8 a b c d x y z w
    (fun a b c d x y z w => (a*a + b*b + c*c + d*d) * (x*x + y*y + z*z + w*w))
    (fun a b c d x y z w => (a*x + b*y + c*z + d*w) * (a*x + b*y + c*z + d*w)
        + (a*y - b*x + c*w - d*z) * (a*y - b*x + c*w - d*z)
        + (a*z - b*w - c*x + d*y) * (a*z - b*w - c*x + d*y)
        + (a*w + b*z - c*y - d*x) * (a*w + b*z - c*y - d*x)) rfl

def FourSq (n : Nat) : Prop :=
  ∃ (m : Nat) (a b c d : Int), 0 < m ∧ (n:Int) * ((m:Int) * m) = a*a + b*b + c*c + d*d

theorem FourSq.mul {p q : Nat} (hp : FourSq p) (hq : FourSq q) : FourSq (p * q) := by
  obtain ⟨m, a, b, c, d, hm, h⟩ := hp
  obtain ⟨l, x, y, z, w, hl, h'⟩ := hq
  refine ⟨m * l, a*x + b*y + c*z + d*w, a*y - b*x + c*w - d*z, a*z - b*w - c*x + d*y,
    a*w + b*z - c*y - d*x, Nat.mul_pos hm hl, ?_⟩
  rw [← euler_four_square, ← h, ← h']
  exact ring4 (p:Int) (q:Int) (m:Int) (l:Int) (fun p q m l => p * q * (m * l * (m * l)))
    (fun p q m l => p * (m * m) * (q * (l * l))) rfl

theorem FourSq.of_mul_sq {n s : Nat} (hs : 0 < s) (h : FourSq (n * (s * s))) : FourSq n := by
  obtain ⟨m, a, b, c, d, hm, h⟩ := h
  refine ⟨s * m, a, b, c, d, Nat.mul_pos hs hm, ?_⟩
  rw [← h]
  exact ring3 (n:Int) (s:Int) (m:Int) (fun n s m => n * (s * m * (s * m)))
    (fun n s m => n * (s * s) * (m * m)) rfl

theorem collision {a b : Nat} (g : Nat → Nat) (hg : ∀ i, i < a → g i < b) (hab : b < a) :
    ∃ i j, i < j ∧ j < a ∧ g i = g j := by
  cases search a (fun j => !(Nat.beq (cnt j (fun i => Nat.beq (g i) (g j))) 0)) with
  | inl hex =>
    obtain ⟨j, hj, hf⟩ := hex
    obtain ⟨i, hi, e⟩ := exists_of_cnt_pos (Nat.pos_of_ne_zero (beq_ne hf))
    exact ⟨i, j, hi, hj, nbeq_eq e⟩
  | inr hall =>
    have inj : ∀ i j, i < j → j < a → g i ≠ g j := by
      intro i j hij hj e
      have h1 : (!(Nat.beq (cnt j (fun i => Nat.beq (g i) (g j))) 0)) = false := hall j hj
      have h2 := all_false_of_cnt_zero (nbeq_eq (not_false_true h1)) i hij
      have h3 : Nat.beq (g i) (g j) = false := h2
      rw [e, nbeq_refl] at h3
      exact nomatch h3
    have : a ≤ b := pigeon g hg (fun i j hi hj e => by
      cases Nat.lt_or_ge i j with
      | inl h => exact absurd e (inj i j h hj)
      | inr h =>
        cases Nat.lt_or_eq_of_le h with
        | inl h' => exact absurd e.symm (inj j i h' hi)
        | inr h' => exact h'.symm)
    exact absurd hab (Nat.not_lt_of_le this)

theorem prime_two_or_odd {p : Nat} (hp : IsPrime p) : p = 2 ∨ ∃ h, 0 < h ∧ p = 2 * h + 1 := by
  obtain ⟨h, hh⟩ := mod_spec p 2
  cases parity_cases p with
  | inl h0 =>
    rw [h0] at hh
    cases hp.2 2 ⟨h, hh⟩ with
    | inl e => exact absurd e (by decide)
    | inr e => exact Or.inl e.symm
  | inr h1 =>
    rw [h1] at hh
    refine Or.inr ⟨h, ?_, hh⟩
    apply Nat.pos_of_ne_zero
    intro e
    rw [e] at hh
    have := hp.1
    rw [hh] at this
    exact absurd this (by decide)

theorem prime_two_sq_add_one {p : Nat} (hp : IsPrime p) :
    ∃ a b r, a * a + b * b + 1 = p * r ∧ 0 < r ∧ r < p := by
  cases prime_two_or_odd hp with
  | inl e => rw [e]; exact ⟨1, 0, 1, rfl, by decide, by decide⟩
  | inr hodd =>
    obtain ⟨h, hh0, hh⟩ := hodd
    have hp0 : 0 < p := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hp.1
    have hhp : h < p := by
      rw [hh, Nat.two_mul]; exact Nat.lt_succ_of_le (Nat.le_add_right h h)

    have clash : ∀ b d, 0 < d → b + d ≤ h → ¬ p ∣ d * (2 * b + d) := by
      intro b d hd hbd hdvd
      have h1 : d < p := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left d b) hbd) hhp
      have h2 : 2 * b + d < p := by
        rw [hh]
        apply Nat.lt_succ_of_le
        rw [Nat.two_mul, Nat.two_mul, Nat.add_assoc]
        exact Nat.add_le_add (Nat.le_trans (Nat.le_add_right b d) hbd) hbd
      exact prime_not_dvd_mul hp hd h1 _ _ (Nat.lt_succ_self _)
        (Nat.lt_of_lt_of_le hd (Nat.le_add_left d _)) h2 hdvd
    have hNle : ∀ b, b ≤ h → 1 + b * b ≤ p * p := by
      intro b hb
      have h1 : b + 1 ≤ p := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hb hhp)
      apply Nat.le_trans _ (Nat.mul_le_mul h1 h1)
      have e : (b + 1) * (b + 1) = 1 + b * b + (b + b) :=
        zcast_inj (ring1 (b:Int) (fun b => (b + 1) * (b + 1)) (fun b => 1 + b * b + (b + b)) rfl)
      rw [e]; exact Nat.le_add_right _ _
    let N : Nat → Nat := fun b => p * p - (1 + b * b)
    have hN : ∀ b, b ≤ h → N b + (1 + b * b) = p * p := fun b hb => nsub_add_cancel (hNle b hb)
    let g : Nat → Nat := fun i => if i ≤ h then i * i % p else N (i - (h+1)) % p
    have g1 : ∀ i, i ≤ h → g i = i * i % p := fun i hi => ite_eq_left hi
    have g2 : ∀ b, g (h + 1 + b) = N b % p := fun b => by
      show (if h + 1 + b ≤ h then (h+1+b) * (h+1+b) % p else N (h + 1 + b - (h+1)) % p) = _
      rw [ite_eq_right (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self h)
        (Nat.le_add_right _ b))), nadd_sub_cancel_left]
    have hglt : ∀ i, i < 2 * h + 2 → g i < p := fun i _ => by
      show (if i ≤ h then i * i % p else N (i - (h+1)) % p) < p
      by_cases hi : i ≤ h
      · rw [ite_eq_left hi]; exact Nat.mod_lt _ hp0
      · rw [ite_eq_right hi]; exact Nat.mod_lt _ hp0
    obtain ⟨i, j, hij, hj, e⟩ := collision g hglt (by rw [hh]; exact Nat.lt_succ_self _)

    have finish : ∀ a b, a ≤ h → b ≤ h → p ∣ a * a + b * b + 1 →
        ∃ a b r, a * a + b * b + 1 = p * r ∧ 0 < r ∧ r < p := by
      intro a b ha hb ⟨r, hr⟩
      refine ⟨a, b, r, hr, ?_, ?_⟩
      · apply Nat.pos_of_ne_zero
        intro e; rw [e] at hr; exact absurd hr (fun e => Nat.noConfusion e)
      · apply Nat.lt_of_not_le
        intro hpr
        have h1 : p * p ≤ a * a + b * b + 1 := by rw [hr]; exact Nat.mul_le_mul (Nat.le_refl p) hpr
        have h2 : a * a + b * b + 1 ≤ h * h + h * h + 1 :=
          Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul ha ha) (Nat.mul_le_mul hb hb)) 1
        have h3 : h * h + h * h + 1 < p * p := by
          have e : p * p = h * h + h * h + 1 + (2 * (h * h) + 4 * h) := by
            rw [hh]
            exact zcast_inj (ring1 (h:Int) (fun h => (2 * h + 1) * (2 * h + 1))
              (fun h => h * h + h * h + 1 + (2 * (h * h) + 4 * h)) rfl)
          rw [e]
          apply Nat.lt_add_of_pos_right
          exact Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 3) hh0) (Nat.le_add_left _ _)
        exact Nat.not_lt_of_le (Nat.le_trans h1 h2) h3
    by_cases hjh : j ≤ h
    ·
      have hih : i ≤ h := Nat.le_trans (Nat.le_of_lt hij) hjh
      rw [g1 i hih, g1 j hjh] at e
      obtain ⟨d, hd⟩ := lt_diff hij
      obtain ⟨u, hu⟩ := mod_spec (i*i) p
      obtain ⟨w, hw⟩ := mod_spec (j*j) p
      rw [← e] at hw
      exfalso
      apply clash i d hd.1 (by rw [← hd.2]; exact hjh)
      apply dvd_of_add (a := p * u) _ ⟨u, rfl⟩
      refine ⟨w, ?_⟩
      apply nadd_right_cancel (c := i * i % p)
      rw [← hw, hd.2]
      conv => lhs; rw [Nat.add_right_comm, ← hu]
      exact zcast_inj (ring2 (i:Int) (d:Int) (fun i d => i * i + d * (2 * i + d))
        (fun i d => (i + d) * (i + d)) rfl)
    · have hjh' : h + 1 ≤ j := Nat.lt_of_not_le hjh
      obtain ⟨c, hc⟩ := Nat.le.dest hjh'
      have hch : c ≤ h := by
        rw [← hc] at hj
        have : h + 1 + c < h + 1 + (h + 1) := by
          have e2 : 2 * h + 2 = h + 1 + (h + 1) := by
            exact zcast_inj (ring1 (h:Int) (fun h => 2 * h + 2) (fun h => h + 1 + (h + 1)) rfl)
          rw [← e2]; exact hj
        exact Nat.le_of_lt_succ (Nat.lt_of_add_lt_add_left this)
      obtain ⟨w, hw⟩ := mod_spec (N c) p
      by_cases hih : i ≤ h
      ·
        rw [g1 i hih, ← hc, g2 c] at e
        obtain ⟨u, hu⟩ := mod_spec (i*i) p
        apply finish i c hih hch
        apply dvd_of_add (a := p * w) _ ⟨w, rfl⟩
        refine ⟨u + p, ?_⟩
        rw [Nat.mul_add, ← hN c hch]
        conv => rhs; rw [hw, ← e]
        conv => lhs; rw [hu]
        exact zcast_inj (ring4 ((p:Int) * w) ((p:Int) * u) ((i * i % p : Nat) : Int) ((c:Int) * c)
          (fun a b r c => a + (b + r + c + 1)) (fun a b r c => b + (a + r + (1 + c))) rfl)
      ·
        have hih' : h + 1 ≤ i := Nat.lt_of_not_le hih
        obtain ⟨b, hb⟩ := Nat.le.dest hih'
        rw [← hb, ← hc, g2 b, g2 c] at e
        have hbc : b < c := by
          rw [← hb, ← hc] at hij; exact Nat.lt_of_add_lt_add_left hij
        obtain ⟨d, hd⟩ := lt_diff hbc
        obtain ⟨u, hu⟩ := mod_spec (N b) p
        rw [← e] at hw
        exfalso
        apply clash b d hd.1 (by rw [← hd.2]; exact hch)
        apply dvd_of_add (a := p * w) _ ⟨w, rfl⟩
        refine ⟨u, ?_⟩
        have h1 := hN b (Nat.le_trans (Nat.le_of_lt hbc) hch)
        have h2 := hN c hch
        rw [← h1] at h2
        rw [hd.2] at h2 hw
        rw [hu, hw] at h2
        have h3 : ((p:Int) * w + ((N b % p : Nat) : Int) + (1 + ((b:Int) + d) * (b + d)))
            = (p:Int) * u + ((N b % p : Nat) : Int) + (1 + (b:Int) * b) := zcast_eq h2
        apply zcast_inj
        show (p:Int) * w + (d:Int) * (2 * b + d) = (p:Int) * u
        exact lc1 h3 1 (ring5 ((p:Int) * w) ((p:Int) * u) ((N b % p : Nat) : Int) (b:Int) (d:Int)
          (fun x y r b d => x + d * (2 * b + d) - y)
          (fun x y r b d => 1 * (x + r + (1 + (b + d) * (b + d)) - (y + r + (1 + b * b)))) rfl)

theorem four_squares_rational : ∀ (N n : Nat), n < N → 0 < n → FourSq n
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | N+1, n, hN, hn => by
    cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hn) with
    | inr h1 =>
      rw [← h1]
      exact ⟨1, 1, 0, 0, 0, by decide, rfl⟩
    | inl h2 =>
      obtain ⟨p, hp, c, hc⟩ := exists_prime_dvd (n+1) n (Nat.lt_succ_self n) h2
      have hc0 : 0 < c := by
        apply Nat.pos_of_ne_zero
        intro e; rw [e] at hc; rw [hc] at hn; exact absurd hn (Nat.lt_irrefl 0)
      have hp0 : 0 < p := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hp.1
      cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hc0) with
      | inr hc1 =>

        obtain ⟨a, b, r, hr, hr0, hrp⟩ := prime_two_sq_add_one hp
        have hnp : n = p := by rw [hc, ← hc1, Nat.mul_one]
        rw [hnp] at hN ⊢
        have h3 : FourSq (p * r) := ⟨1, a, b, 1, 0, by decide, by
          have hZ : (a:Int) * a + b * b + 1 = p * r := zcast_eq hr
          show ((p:Int) * r) * (1 * 1) = _
          rw [← hZ]
          exact ring2 (a:Int) (b:Int) (fun a b => (a * a + b * b + 1) * (1 * 1))
            (fun a b => a * a + b * b + 1 * 1 + 0 * 0) rfl⟩
        have h4 := h3.mul (four_squares_rational N r (lt_pred_of hrp hN) hr0)
        rw [nmul_assoc] at h4
        exact h4.of_mul_sq hr0
      | inl hc2 =>
        have hcn : c < n := by
          rw [hc]
          have := Nat.mul_lt_mul_of_pos_right hp.1 hc0
          rw [Nat.one_mul] at this; exact this
        have hpn : p < n := by
          rw [hc]
          have := Nat.mul_lt_mul_of_pos_left hc2 hp0
          rw [Nat.mul_one] at this; exact this
        rw [hc]
        exact (four_squares_rational N p (lt_pred_of hpn hN) hp0).mul
          (four_squares_rational N c (lt_pred_of hcn hN) hc0)

theorem centered (x : Nat) {z : Nat} (hz : 0 < z) :
    ∃ (x₀ r : Int) (s : Nat), (x:Int) = z * x₀ + r ∧ r * r = (s:Int) * s ∧ 2 * s ≤ z ∧
      (s = 0 → z ∣ x) := by
  obtain ⟨r, hr, hx⟩ := div_spec x hz
  generalize x / z = q at hx
  have hxZ : (x:Int) = (z:Int) * q + r := zcast_eq hx
  cases Nat.le_total (2 * r) z with
  | inl h => exact ⟨q, r, r, hxZ, rfl, h, fun e => ⟨q, by rw [hx, e]; rfl⟩⟩
  | inr h =>
    obtain ⟨s, hs⟩ := Nat.le.dest (Nat.le_of_lt hr)
    refine ⟨(q:Int) + 1, -(s:Int), s, ?_, ?_, ?_, ?_⟩
    · have hzZ : (z:Int) = r + s := zcast_eq hs.symm
      rw [hxZ, hzZ]
      exact ring3 (q:Int) (r:Int) (s:Int) (fun q r s => (r + s) * q + r)
        (fun q r s => (r + s) * (q + 1) + -s) rfl
    · exact ring1 (s:Int) (fun s => -s * -s) (fun s => s * s) rfl
    · rw [← hs, Nat.two_mul] at h
      have h1 : s ≤ r := Nat.le_of_not_lt (fun hlt => Nat.not_lt_of_le h (Nat.add_lt_add_left hlt r))
      rw [← hs, Nat.two_mul]
      exact Nat.add_le_add_right h1 s
    · intro e
      rw [e] at hs
      exact absurd hr (by rw [← hs]; exact Nat.lt_irrefl _)

theorem half_bound {z t s s' : Nat} (hz : 0 < z) (hs : 2 * s ≤ z) (hs' : 2 * s' ≤ z)
    (h : z * t = s * s + s' * s') : t < z := by
  have h1 : 4 * (z * t) ≤ 2 * (z * z) := by
    have e1 : 4 * (s * s + s' * s') = 2 * s * (2 * s) + 2 * s' * (2 * s') :=
      zcast_inj (ring2 (s:Int) (s':Int) (fun s t => 4 * (s * s + t * t))
        (fun s t => 2 * s * (2 * s) + 2 * t * (2 * t)) rfl)
    rw [h, e1, Nat.two_mul (z * z)]
    exact Nat.add_le_add (Nat.mul_le_mul hs hs) (Nat.mul_le_mul hs' hs')
  apply Nat.lt_of_not_le
  intro hzt
  have h2 : 4 * (z * z) ≤ 2 * (z * z) :=
    Nat.le_trans (Nat.mul_le_mul (Nat.le_refl 4) (Nat.mul_le_mul (Nat.le_refl z) hzt)) h1
  have h4 : 2 * (z * z) < 4 * (z * z) := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.mul_pos hz hz)
  exact Nat.not_lt_of_le h2 h4

theorem descent_size {z s s' : Nat} {t : Int} (hz : 0 < z) (hs : 2 * s ≤ z) (hs' : 2 * s' ≤ z)
    (h : (z:Int) * t = (s:Int) * s + (s':Int) * s') :
    (s = 0 ∧ s' = 0) ∨ ∃ t' : Nat, t = (t':Int) ∧ 0 < t' ∧ t' < z := by
  cases Nat.eq_zero_or_pos (s * s + s' * s') with
  | inl h0 =>
    have h1 := Nat.add_eq_zero_iff.1 h0
    exact Or.inl ⟨mul_self_eq_zero h1.1, mul_self_eq_zero h1.2⟩
  | inr hpos =>
    refine Or.inr ?_
    cases zsign_cases t with
    | inl ht =>
      obtain ⟨t', ht'⟩ := ht
      rw [ht'] at h
      have hN : z * t' = s * s + s' * s' := zcast_inj h
      refine ⟨t', ht', ?_, half_bound hz hs hs' hN⟩
      apply Nat.pos_of_ne_zero
      intro e
      rw [e, Nat.mul_zero] at hN
      rw [← hN] at hpos
      exact absurd hpos (Nat.lt_irrefl 0)
    | inr ht =>
      obtain ⟨t', ht'⟩ := ht
      rw [ht'] at h
      have h2 : ((s * s + s' * s' + z * t' : Nat) : Int) = ((0 : Nat) : Int) := by
        show (s:Int) * s + (s':Int) * s' + (z:Int) * Int.ofNat t' = 0
        exact lc1 h (-1) (ring3 ((s:Int) * s + (s':Int) * s') (z:Int) (Int.ofNat t')
          (fun a z t => a + z * t - 0) (fun a z t => (-1) * (z * -t - a)) rfl)
      rw [(Nat.add_eq_zero_iff.1 (zcast_inj h2)).1] at hpos
      exact absurd hpos (Nat.lt_irrefl 0)

theorem zero_of_sq {r : Int} {s : Nat} (h : r * r = (s:Int) * s) (hs : s = 0) : r = 0 := by
  rw [hs] at h
  exact (zmul_eq_zero h).elim id id

theorem two_sq_of_rational : ∀ (N z : Nat), z < N → 0 < z → ∀ n x y,
    n * (z * z) = x * x + y * y → ∃ a b, n = a * a + b * b
  | 0, _, h, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | N+1, z, hN, hz, n, x, y, h => by
    obtain ⟨x₀, r, s, hx, hr, hs, _⟩ := centered x hz
    obtain ⟨y₀, r', s', hy, hr', hs', _⟩ := centered y hz
    have hZ : (n:Int) * ((z:Int) * z) = (x:Int) * x + (y:Int) * y := zcast_eq h
    rw [hx, hy] at hZ

    have ht : (z:Int) * ((n - (x₀*x₀ + y₀*y₀)) * z - 2 * (r*x₀ + r'*y₀))
        = (s:Int) * s + (s':Int) * s' := by
      rw [← hr, ← hr']
      exact lc1 hZ 1 (ring6 (z:Int) (n:Int) x₀ y₀ r r'
        (fun z n x y r w => z * ((n - (x*x + y*y)) * z - 2 * (r*x + w*y)) - (r*r + w*w))
        (fun z n x y r w => 1 * (n * (z*z) - ((z*x + r) * (z*x + r) + (z*y + w) * (z*y + w)))) rfl)
    cases descent_size hz hs hs' ht with
    | inl h0 =>
      rw [zero_of_sq hr h0.1, zero_of_sq hr' h0.2] at hZ
      obtain ⟨a, ha⟩ := zabs x₀
      obtain ⟨b, hb⟩ := zabs y₀
      refine ⟨a, b, zcast_inj ?_⟩
      show (n:Int) = ((a * a : Nat) : Int) + ((b * b : Nat) : Int)
      rw [← ha, ← hb]
      apply zmul_left_cancel (zmul_ne_zero (zcast_ne_zero hz) (zcast_ne_zero hz))
      exact lc1 hZ 1 (ring4 (z:Int) (n:Int) x₀ y₀ (fun z n x y => z * z * n - z * z * (x*x + y*y))
        (fun z n x y => 1 * (n * (z*z) - ((z*x + 0) * (z*x + 0) + (z*y + 0) * (z*y + 0)))) rfl)
    | inr hpos =>
      obtain ⟨t, et, ht0, htz⟩ := hpos
      obtain ⟨a, ha⟩ := zabs ((t:Int) * x₀ + (x₀*x₀ + y₀*y₀ - n) * r)
      obtain ⟨b, hb⟩ := zabs ((t:Int) * y₀ + (x₀*x₀ + y₀*y₀ - n) * r')
      apply two_sq_of_rational N t (lt_pred_of htz hN) ht0 n a b
      apply zcast_inj
      show (n:Int) * ((t:Int) * t) = ((a * a : Nat) : Int) + ((b * b : Nat) : Int)
      rw [← ha, ← hb, ← et]
      exact lc1 hZ ((x₀*x₀ + y₀*y₀ - n) * (x₀*x₀ + y₀*y₀ - n)) (ring6 (z:Int) (n:Int) x₀ y₀ r r'
        (fun z n x y r w =>
          n * (((n - (x*x + y*y)) * z - 2 * (r*x + w*y)) * ((n - (x*x + y*y)) * z - 2 * (r*x + w*y)))
          - ((((n - (x*x + y*y)) * z - 2 * (r*x + w*y)) * x + (x*x + y*y - n) * r)
              * (((n - (x*x + y*y)) * z - 2 * (r*x + w*y)) * x + (x*x + y*y - n) * r)
            + (((n - (x*x + y*y)) * z - 2 * (r*x + w*y)) * y + (x*x + y*y - n) * w)
              * (((n - (x*x + y*y)) * z - 2 * (r*x + w*y)) * y + (x*x + y*y - n) * w)))
        (fun z n x y r w => (x*x + y*y - n) * (x*x + y*y - n)
          * (n * (z*z) - ((z*x + r) * (z*x + r) + (z*y + w) * (z*y + w)))) rfl)

theorem prime_two_sq {q : Nat} (hq : IsPrime q) : ∀ (N r : Nat), r < N → 0 < r → r < q → ∀ x y,
    q * r = x * x + y * y → ∃ a b, q = a * a + b * b
  | 0, _, h, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | N+1, r, hN, hr, hrq, x, y, h => by
    cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hr) with
    | inr h1 => exact ⟨x, y, by rw [← h, ← h1, Nat.mul_one]⟩
    | inl h2 =>
      obtain ⟨x₀, u, s, hx, hu, hs, _⟩ := centered x hr
      obtain ⟨y₀, w, s', hy, hw, hs', _⟩ := centered y hr
      have hZ : (q:Int) * (r:Int) = (x:Int) * x + (y:Int) * y := zcast_eq h
      rw [hx, hy] at hZ
      have ht : (r:Int) * (q - r * (x₀*x₀ + y₀*y₀) - 2 * (x₀*u + y₀*w))
          = (s:Int) * s + (s':Int) * s' := by
        rw [← hu, ← hw]
        exact lc1 hZ 1 (ring6 (r:Int) (q:Int) x₀ y₀ u w
          (fun r q x y u w => r * (q - r * (x*x + y*y) - 2 * (x*u + y*w)) - (u*u + w*w))
          (fun r q x y u w => 1 * (q * r - ((r*x + u) * (r*x + u) + (r*y + w) * (r*y + w)))) rfl)
      cases descent_size hr hs hs' ht with
      | inl h0 =>

        exfalso
        rw [zero_of_sq hu h0.1, zero_of_sq hw h0.2] at hZ
        obtain ⟨a, ha⟩ := zabs x₀
        obtain ⟨b, hb⟩ := zabs y₀
        have hdvd : r ∣ q := ⟨a * a + b * b, by
          apply zcast_inj
          show (q:Int) = (r:Int) * (((a * a : Nat) : Int) + ((b * b : Nat) : Int))
          rw [← ha, ← hb]
          apply zmul_left_cancel (zcast_ne_zero hr)
          exact lc1 hZ 1 (ring4 (r:Int) (q:Int) x₀ y₀ (fun r q x y => r * q - r * (r * (x*x + y*y)))
            (fun r q x y => 1 * (q * r - ((r*x + 0) * (r*x + 0) + (r*y + 0) * (r*y + 0)))) rfl)⟩
        cases hq.2 r hdvd with
        | inl e => rw [e] at h2; exact absurd h2 (Nat.lt_irrefl 1)
        | inr e => rw [e] at hrq; exact absurd hrq (Nat.lt_irrefl q)
      | inr hpos =>
        obtain ⟨t, et, ht0, htr⟩ := hpos
        obtain ⟨a, ha⟩ := zabs ((q:Int) - r * (x₀*x₀ + y₀*y₀) - (u*x₀ + w*y₀))
        obtain ⟨b, hb⟩ := zabs (w*x₀ - u*y₀)
        apply prime_two_sq hq N t (lt_pred_of htr hN) ht0 (Nat.lt_trans htr hrq) a b
        apply zcast_inj
        show (q:Int) * (t:Int) = ((a * a : Nat) : Int) + ((b * b : Nat) : Int)
        rw [← ha, ← hb, ← et]
        exact lc1 hZ (x₀*x₀ + y₀*y₀) (ring6 (r:Int) (q:Int) x₀ y₀ u w
          (fun r q x y u w => q * (q - r * (x*x + y*y) - 2 * (x*u + y*w))
            - ((q - r * (x*x + y*y) - (u*x + w*y)) * (q - r * (x*x + y*y) - (u*x + w*y))
              + (w*x - u*y) * (w*x - u*y)))
          (fun r q x y u w => (x*x + y*y)
            * (q * r - ((r*x + u) * (r*x + u) + (r*y + w) * (r*y + w)))) rfl)

theorem two_sq_mod4 (a b : Nat) : (a * a + b * b) % 4 ≠ 3 := by
  obtain ⟨c, hc⟩ := mod_spec a 2
  obtain ⟨d, hd⟩ := mod_spec b 2
  have ha := parity_cases a
  have hb := parity_cases b
  generalize a % 2 = r at hc ha
  generalize b % 2 = s at hd hb
  have e : a * a + b * b = 4 * (c * c + c * r + (d * d + d * s)) + (r * r + s * s) := by
    rw [hc, hd]
    exact zcast_inj (ring4 (c:Int) (d:Int) (r:Int) (s:Int)
      (fun c d r s => (2*c + r) * (2*c + r) + (2*d + s) * (2*d + s))
      (fun c d r s => 4 * (c*c + c*r + (d*d + d*s)) + (r*r + s*s)) rfl)
  intro h
  cases ha with
  | inl h0 =>
    cases hb with
    | inl h1 => rw [h0, h1] at e; rw [mod_eq_of e (by decide)] at h; exact absurd h (by decide)
    | inr h1 => rw [h0, h1] at e; rw [mod_eq_of e (by decide)] at h; exact absurd h (by decide)
  | inr h0 =>
    cases hb with
    | inl h1 => rw [h0, h1] at e; rw [mod_eq_of e (by decide)] at h; exact absurd h (by decide)
    | inr h1 => rw [h0, h1] at e; rw [mod_eq_of e (by decide)] at h; exact absurd h (by decide)

theorem prime_dvd_two_sq {q x y : Nat} (hq : IsPrime q) (h4 : q % 4 = 3) (h : q ∣ x * x + y * y) :
    q ∣ x ∧ q ∣ y := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hq.1
  obtain ⟨c, hc⟩ := h
  obtain ⟨x₀, u, s, hx, hu, hs, dx⟩ := centered x hq0
  obtain ⟨y₀, w, s', hy, hw, hs', dy⟩ := centered y hq0
  have hZ : (x:Int) * x + (y:Int) * y = (q:Int) * c := zcast_eq hc
  rw [hx, hy] at hZ
  have ht : (q:Int) * (c - q * (x₀*x₀ + y₀*y₀) - 2 * (x₀*u + y₀*w))
      = (s:Int) * s + (s':Int) * s' := by
    rw [← hu, ← hw]
    exact lc1 hZ (-1) (ring6 (q:Int) (c:Int) x₀ y₀ u w
      (fun q c x y u w => q * (c - q * (x*x + y*y) - 2 * (x*u + y*w)) - (u*u + w*w))
      (fun q c x y u w => (-1) * ((q*x + u) * (q*x + u) + (q*y + w) * (q*y + w) - q * c)) rfl)
  cases descent_size hq0 hs hs' ht with
  | inl h0 => exact ⟨dx h0.1, dy h0.2⟩
  | inr hpos =>
    obtain ⟨t, et, ht0, htq⟩ := hpos
    rw [et] at ht
    obtain ⟨a, b, hab⟩ := prime_two_sq hq (t+1) t (Nat.lt_succ_self t) ht0 htq s s' (zcast_inj ht)
    rw [hab] at h4
    exact absurd h4 (two_sq_mod4 a b)

theorem not_two_sq_of_odd_power {q m : Nat} (hq : IsPrime q) (h4 : q % 4 = 3) (hm : ¬ q ∣ m) :
    ∀ e a b, q ^ (2*e+1) * m ≠ a * a + b * b := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hq.1

  have step : ∀ K a b, q * K = a * a + b * b → ∃ a' b', K = q * (a' * a' + b' * b') := by
    intro K a b h
    obtain ⟨⟨a', ha⟩, ⟨b', hb⟩⟩ := prime_dvd_two_sq hq h4 ⟨K, h.symm⟩
    refine ⟨a', b', ?_⟩
    apply Nat.eq_of_mul_eq_mul_left hq0
    rw [h, ha, hb]
    exact zcast_inj (ring3 (q:Int) (a':Int) (b':Int) (fun q a b => q * a * (q * a) + q * b * (q * b))
      (fun q a b => q * (q * (a * a + b * b))) rfl)
  intro e
  induction e with
  | zero =>
    intro a b h
    have h1 : q ^ (2*0+1) = q := by
      show 1 * q = q
      exact Nat.one_mul q
    rw [h1] at h
    obtain ⟨a', b', h2⟩ := step m a b h
    exact hm ⟨_, h2⟩
  | succ e ih =>
    intro a b h
    have h1 : q ^ (2*(e+1)+1) * m = q * (q * (q ^ (2*e+1) * m)) := by
      show q ^ (2*e+1) * q * q * m = _
      exact zcast_inj (ring3 ((q ^ (2*e+1) : Nat) : Int) (q:Int) (m:Int) (fun p q m => p * q * q * m)
        (fun p q m => q * (q * (p * m))) rfl)
    rw [h1] at h
    obtain ⟨a', b', h2⟩ := step _ a b h
    exact ih a' b' (Nat.eq_of_mul_eq_mul_left hq0 h2)

theorem six_not_two_sq (a b : Nat) : 6 ≠ a * a + b * b :=
  not_two_sq_of_odd_power (q := 3) (m := 2) (primeB_spec rfl) rfl
    (fun ⟨c, hc⟩ => by
      cases c with
      | zero => exact absurd hc (by decide)
      | succ c =>
        have h : 3 ≤ 2 := by rw [hc]; exact Nat.le_add_left 3 (3 * c)
        exact absurd h (by decide)) 0 a b

end DesignKit
