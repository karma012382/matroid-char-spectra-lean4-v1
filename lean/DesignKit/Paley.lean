import DesignKit.Hadamard
import DesignKit.Squares
set_option genInjectivity false
set_option genCtorIdx false
namespace DesignKit

theorem perm_fiber {n : Nat} {σ : Nat → Nat} (h : ∀ i, i < n → σ i < n)
    (inj : ∀ i j, i < n → j < n → σ i = σ j → i = j) :
    ∀ j, j < n → cnt n (fun i => Nat.beq (σ i) j) = 1 := by
  apply all_one_of_sum
  · intro j _
    apply Nat.le_of_not_lt
    intro h2
    obtain ⟨i, hi, ei, _⟩ := exists_avoid1 h2 0
    obtain ⟨i', hi', ei', hne⟩ := exists_avoid1 h2 i
    exact hne (inj i' i hi' hi ((nbeq_eq ei').trans (nbeq_eq ei).symm))
  · rw [S_congr (fun j _ => cnt_S n _), S_swap, S_congr (fun i hi => S_beq_one (h i hi)), S_const,
      zmul_one]

theorem perm_surj {n : Nat} {σ : Nat → Nat} (h : ∀ i, i < n → σ i < n)
    (inj : ∀ i j, i < n → j < n → σ i = σ j → i = j) {j : Nat} (hj : j < n) :
    ∃ i, i < n ∧ σ i = j := by
  obtain ⟨i, hi, e⟩ := exists_of_cnt_pos (f := fun i => Nat.beq (σ i) j)
    (by rw [perm_fiber h inj j hj]; exact Nat.succ_pos 0)
  exact ⟨i, hi, nbeq_eq e⟩

theorem S_perm {n : Nat} {σ : Nat → Nat} (h : ∀ i, i < n → σ i < n)
    (inj : ∀ i j, i < n → j < n → σ i = σ j → i = j) (f : Nat → Int) :
    S n (fun i => f (σ i)) = S n f := by
  have e1 : S n (fun i => f (σ i)) = S n (fun i => S n (fun j => ind (Nat.beq (σ i) j) * f j)) :=
    S_congr (fun i hi => (S_beq (h i hi) f).symm)
  rw [e1, S_swap]
  apply S_congr
  intro j hj
  rw [S_mul_right, ← cnt_S, perm_fiber h inj j hj]; exact Int.one_mul _

theorem cnt_perm {n : Nat} {σ : Nat → Nat} (h : ∀ i, i < n → σ i < n)
    (inj : ∀ i j, i < n → j < n → σ i = σ j → i = j) (f : Nat → Bool) :
    cnt n (fun i => f (σ i)) = cnt n f := by
  apply zcast_inj; rw [cnt_S, cnt_S]; exact S_perm h inj (fun i => ind (f i))

def Cg (q : Nat) (a b : Int) : Prop := ∃ z : Int, a - b = q * z

theorem Cg.refl (q : Nat) (a : Int) : Cg q a a := ⟨0, by rw [zsub_self, zmul_zero]⟩

theorem Cg.symm {q : Nat} {a b : Int} (h : Cg q a b) : Cg q b a := by
  obtain ⟨z, hz⟩ := h
  exact ⟨-z, lc1 hz (-1) (ring4 a b (q:Int) z (fun a b q z => (b - a) - q * (-z))
    (fun a b q z => (-1) * ((a - b) - q * z)) rfl)⟩

theorem Cg.trans {q : Nat} {a b c : Int} (h : Cg q a b) (h' : Cg q b c) : Cg q a c := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨w, hw⟩ := h'
  exact ⟨z + w, lc2 hz hw 1 1 (ring6 a b c (q:Int) z w (fun a b c q z w => (a - c) - q * (z + w))
    (fun a b c q z w => 1 * ((a - b) - q * z) + 1 * ((b - c) - q * w)) rfl)⟩

theorem Cg.add {q : Nat} {a b c d : Int} (h : Cg q a b) (h' : Cg q c d) :
    Cg q (a + c) (b + d) := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨w, hw⟩ := h'
  exact ⟨z + w, lc2 hz hw 1 1 (ring8 a b c d (q:Int) z w 0
    (fun a b c d q z w _ => (a + c - (b + d)) - q * (z + w))
    (fun a b c d q z w _ => 1 * ((a - b) - q * z) + 1 * ((c - d) - q * w)) rfl)⟩

theorem Cg.mul {q : Nat} {a b c d : Int} (h : Cg q a b) (h' : Cg q c d) :
    Cg q (a * c) (b * d) := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨w, hw⟩ := h'
  exact ⟨z * c + b * w, lc2 hz hw c b (ring8 a b c d (q:Int) z w 0
    (fun a b c d q z w _ => (a * c - b * d) - q * (z * c + b * w))
    (fun a b c d q z w _ => c * ((a - b) - q * z) + b * ((c - d) - q * w)) rfl)⟩

theorem cg_self (q : Nat) : Cg q (q:Int) 0 :=
  ⟨1, ring1 (q:Int) (fun q => q - 0) (fun q => q * 1) rfl⟩

theorem cg_mod (q a : Nat) : Cg q ((a % q : Nat) : Int) (a : Int) := by
  obtain ⟨t, ht⟩ := mod_spec a q
  have hZ : (a:Int) = q * t + ((a % q : Nat) : Int) := zcast_eq ht
  exact ⟨-(t:Int), lc1 hZ (-1) (ring4 (a:Int) (q:Int) (t:Int) ((a % q : Nat) : Int)
    (fun a q t r => (r - a) - q * (-t)) (fun a q t r => (-1) * (a - (q * t + r))) rfl)⟩

theorem cg_eq {q x y : Nat} (hx : x < q) (hy : y < q) (h : Cg q x y) : x = y := by
  obtain ⟨z, hz⟩ := h
  cases zsign_cases z with
  | inl h =>
    obtain ⟨m, hm⟩ := h
    rw [hm] at hz
    have e : q * 0 + x = q * m + y := zcast_inj (lc1 hz 1 (ring4 (q:Int) (x:Int) (y:Int) (m:Int)
      (fun q x y m => (q * 0 + x) - (q * m + y)) (fun q x y m => 1 * ((x - y) - q * m)) rfl))
    exact (divmod_unique hx hy e).2
  | inr h =>
    obtain ⟨m, hm⟩ := h
    rw [hm] at hz
    have e : q * m + x = q * 0 + y := zcast_inj (lc1 hz 1 (ring4 (q:Int) (x:Int) (y:Int) (m:Int)
      (fun q x y m => (q * m + x) - (q * 0 + y)) (fun q x y m => 1 * ((x - y) - q * (-m))) rfl))
    exact (divmod_unique hx hy e).2

theorem mod_eq_of_cg {q a b : Nat} (hq : 0 < q) (h : Cg q a b) : a % q = b % q :=
  cg_eq (Nat.mod_lt a hq) (Nat.mod_lt b hq) ((cg_mod q a).trans (h.trans (cg_mod q b).symm))

theorem cg_of_mod_eq {q a b : Nat} (h : a % q = b % q) : Cg q a b := by
  have h1 := (cg_mod q a).symm
  rw [h] at h1
  exact h1.trans (cg_mod q b)

theorem dvd_of_cg {q a : Nat} (h : Cg q a 0) : q ∣ a := by
  obtain ⟨z, hz⟩ := h
  cases zsign_cases z with
  | inl h =>
    obtain ⟨m, hm⟩ := h
    rw [hm] at hz
    exact ⟨m, zcast_inj (lc1 hz 1 (ring3 (q:Int) (a:Int) (m:Int) (fun q a m => a - q * m)
      (fun q a m => 1 * ((a - 0) - q * m)) rfl))⟩
  | inr h =>
    obtain ⟨m, hm⟩ := h
    rw [hm] at hz
    have e : a + q * m = 0 := zcast_inj (lc1 hz 1 (ring3 (q:Int) (a:Int) (m:Int)
      (fun q a m => (a + q * m) - 0) (fun q a m => 1 * ((a - 0) - q * (-m))) rfl))
    exact ⟨0, (Nat.add_eq_zero_iff.1 e).1⟩

theorem cg_of_dvd {q a : Nat} (h : q ∣ a) : Cg q a 0 := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, by rw [hc]; exact ring2 (q:Int) (c:Int) (fun q c => q * c - 0) (fun q c => q * c) rfl⟩

theorem prime_cancel {q a : Nat} {b c : Int} (hq : IsPrime q) (ha : ¬ q ∣ a)
    (h : Cg q (a * b) (a * c)) : Cg q b c := by
  obtain ⟨z, hz⟩ := h
  have key : ∀ m : Nat, Cg q ((a * m : Nat) : Int) 0 → ∃ t, m = q * t := by
    intro m hm
    cases prime_dvd_mul hq (dvd_of_cg hm) with
    | inl h => exact absurd h ha
    | inr h => exact h
  cases zsign_cases (b - c) with
  | inl h =>
    obtain ⟨m, hm⟩ := h
    obtain ⟨t, ht⟩ := key m ⟨z, by
      have hm' : (b - c) = (m:Int) := hm
      exact lc2 hz hm' 1 (-(a:Int)) (ring6 (a:Int) b c (q:Int) z (m:Int)
        (fun a b c q z m => (a * m - 0) - q * z)
        (fun a b c q z m => 1 * ((a * b - a * c) - q * z) + (-a) * ((b - c) - m)) rfl)⟩
    exact ⟨t, by rw [hm, ht]; rfl⟩
  | inr h =>
    obtain ⟨m, hm⟩ := h
    obtain ⟨t, ht⟩ := key m ⟨-z, by
      have hm' : (b - c) = -(m:Int) := hm
      exact lc2 hz hm' (-1) (a:Int) (ring6 (a:Int) b c (q:Int) z (m:Int)
        (fun a b c q z m => (a * m - 0) - q * (-z))
        (fun a b c q z m => (-1) * ((a * b - a * c) - q * z) + a * ((b - c) - (-m))) rfl)⟩
    refine ⟨-(t:Int), ?_⟩
    rw [hm, ht]
    exact ring2 (q:Int) (t:Int) (fun q t => -(q * t)) (fun q t => q * (-t)) rfl

theorem sq_cg {q c e : Nat} (hq : IsPrime q) (h : Cg q ((c:Int) * c) ((e:Int) * e)) :
    Cg q c e ∨ q ∣ c + e := by
  cases Nat.eq_zero_or_pos ((c + e) % q) with
  | inl h0 =>
    obtain ⟨t, ht⟩ := mod_spec (c + e) q
    rw [h0, Nat.add_zero] at ht
    exact Or.inr ⟨t, ht⟩
  | inr h0 =>
    refine Or.inl (prime_cancel (a := c + e) hq ?_ ?_)
    · intro ⟨t, ht⟩
      rw [mod_eq_of (q := t) (r := 0) (by rw [Nat.add_zero]; exact ht)
        (Nat.lt_of_lt_of_le (Nat.succ_pos 1) hq.1)] at h0
      exact Nat.lt_irrefl 0 h0
    · obtain ⟨z, hz⟩ := h
      exact ⟨z, lc1 hz 1 (ring4 (c:Int) (e:Int) (q:Int) z
        (fun c e q z => ((c + e) * c - (c + e) * e) - q * z)
        (fun c e q z => 1 * ((c * c - e * e) - q * z)) rfl)⟩

theorem mulmod_inj {q u : Nat} (hq : IsPrime q) (hu : ¬ q ∣ u) :
    ∀ i j, i < q → j < q → u * i % q = u * j % q → i = j := fun _ _ hi hj e =>
  cg_eq hi hj (prime_cancel hq hu (cg_of_mod_eq e))

noncomputable def qr (q x : Nat) : Bool :=
  !(Nat.beq x 0) && !(Nat.beq (cnt q (fun c => Nat.beq (c * c % q) x)) 0)

theorem nbeq_ne {x y : Nat} (h : x ≠ y) : Nat.beq x y = false := by
  cases e : Nat.beq x y with
  | true => exact absurd (nbeq_eq e) h
  | false => rfl

theorem qr_root {q x : Nat} (h : qr q x = true) : x ≠ 0 ∧ ∃ c, c < q ∧ c * c % q = x := by
  refine ⟨beq_ne (band_left h), ?_⟩
  obtain ⟨c, hc, e⟩ := exists_of_cnt_pos (Nat.pos_of_ne_zero (beq_ne (band_right h)))
  exact ⟨c, hc, nbeq_eq e⟩

theorem qr_of_cg {q x c : Nat} (hq : 0 < q) (hx : x < q) (h0 : x ≠ 0)
    (h : Cg q ((c:Int) * c) x) : qr q x = true := by
  have hr : (c % q) * (c % q) % q = x := by
    have h1 : Cg q (((c % q) * (c % q) : Nat) : Int) (x : Int) :=
      ((cg_mod q c).mul (cg_mod q c)).trans h
    rw [mod_eq_of_cg hq h1, mod_of_lt hx]
  have h2 : 0 < cnt q (fun c => Nat.beq (c * c % q) x) :=
    cnt_pos (i := c % q) (Nat.mod_lt c hq) (by
      show Nat.beq ((c % q) * (c % q) % q) x = true
      rw [hr]; exact nbeq_refl x)
  apply band_intro
  · rw [nbeq_ne h0]; rfl
  · rw [nbeq_ne (Nat.ne_of_gt h2)]; rfl

theorem qr_cg {q x : Nat} (h : qr q x = true) :
    x ≠ 0 ∧ ∃ c, c < q ∧ Cg q ((c:Int) * c) x := by
  obtain ⟨h0, c, hc, e⟩ := qr_root h
  refine ⟨h0, c, hc, ?_⟩
  rw [← e]; exact (cg_mod q (c * c)).symm

theorem qr_not_both {q x y : Nat} (hq : IsPrime q) (h4 : q % 4 = 3) (hx : x < q) (hxy : x + y = q)
    (h1 : qr q x = true) (h2 : qr q y = true) : False := by
  obtain ⟨hx0, c, _, hc⟩ := qr_cg h1
  obtain ⟨_, e, _, he⟩ := qr_cg h2
  have h3 : Cg q ((c * c + e * e : Nat) : Int) 0 := by
    have h := hc.add he
    have e1 : (x:Int) + y = q := zcast_eq hxy
    rw [e1] at h
    exact h.trans (cg_self q)
  have hd := (prime_dvd_two_sq hq h4 (dvd_of_cg h3)).1
  have h5 : Cg q (x:Int) 0 := by
    have h6 := (cg_of_dvd hd).mul (cg_of_dvd hd)
    exact hc.symm.trans h6
  exact hx0 (cg_eq (y := 0) hx (Nat.lt_of_lt_of_le (Nat.succ_pos 1) hq.1) h5)

theorem root_count {q x h : Nat} (hq : IsPrime q) (hodd : q = 2 * h + 1) (hx : x < q) :
    S q (fun e => ind (Nat.beq (e * e % q) x)) = ind (Nat.beq 0 x) + 2 * ind (qr q x) := by
  have hq0 : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le x) hx
  by_cases h0 : x = 0
  · rw [h0]
    show _ = 1 + 2 * 0
    rw [show (1 + 2 * 0 : Int) = 1 from rfl, ← S_beq_one hq0]
    apply S_congr
    intro e he
    by_cases e0 : e = 0
    · rw [e0]; rfl
    · rw [nbeq_ne (fun e => e0 e.symm), nbeq_ne (fun e1 => ?_)]
      obtain ⟨t, ht⟩ := mod_spec (e * e) q
      rw [e1, Nat.add_zero] at ht
      have hd : q ∣ e := by
        cases prime_dvd_mul hq ⟨t, ht⟩ with
        | inl h => exact h
        | inr h => exact h
      exact e0 (cg_eq (y := 0) he hq0 (cg_of_dvd hd))
  · rw [nbeq_ne (fun e => h0 e.symm)]
    cases hr : qr q x with
    | false =>
      show _ = (0:Int)
      apply S_eq_zero
      intro e _
      rw [nbeq_ne (fun e1 => ?_)]; · rfl
      have : qr q x = true := qr_of_cg (c := e) hq0 hx h0 (by
        rw [← e1]; exact (cg_mod q (e * e)).symm)
      rw [hr] at this; exact nomatch this
    | true =>
      show _ = (0 + 2 * 1 : Int)
      obtain ⟨_, c, hc, hcx⟩ := qr_cg hr
      have hc0 : c ≠ 0 := by
        intro e
        rw [e] at hcx
        exact h0 (cg_eq hx hq0 hcx.symm)
      obtain ⟨c', hc'⟩ := Nat.le.dest (Nat.le_of_lt hc)
      have hc'q : c' < q := by
        rw [← hc']; exact Nat.lt_add_of_pos_left (Nat.pos_of_ne_zero hc0)
      have hne : c ≠ c' := by
        intro e
        rw [← e, hodd] at hc'
        have h1 : 2 * c + 0 = 2 * h + 1 := by rw [Nat.add_zero, Nat.two_mul]; exact hc'
        exact absurd (divmod_unique (by decide) (by decide) h1).2 (by decide)

      have hcx' : Cg q ((c':Int) * c') x := by
        have h1 : (c:Int) + c' = q := zcast_eq hc'
        refine Cg.trans ⟨c' - c, ?_⟩ hcx
        rw [← h1]
        exact ring2 (c:Int) (c':Int) (fun c d => d * d - c * c) (fun c d => (c + d) * (d - c)) rfl
      have hpt : ∀ e, e < q → ind (Nat.beq (e * e % q) x) = ind (Nat.beq c e) + ind (Nat.beq c' e) := by
        intro e he
        have hyes : Cg q ((e:Int) * e) x → Nat.beq (e * e % q) x = true := by
          intro h1
          have h2 : e * e % q = x := by
            rw [mod_eq_of_cg (b := x) hq0 h1, mod_of_lt hx]
          rw [h2]; exact nbeq_refl x
        by_cases e1 : c = e
        · rw [← e1, nbeq_refl, nbeq_ne (fun e => hne e.symm)]
          rw [← e1] at hyes; rw [hyes hcx]; rfl
        · by_cases e2 : c' = e
          · rw [← e2, nbeq_refl, nbeq_ne hne]
            rw [← e2] at hyes; rw [hyes hcx']; rfl
          · rw [nbeq_ne e1, nbeq_ne e2, nbeq_ne (fun e3 => ?_)]; · rfl
            have h1 : Cg q ((e:Int) * e) x := by rw [← e3]; exact (cg_mod q (e * e)).symm
            cases sq_cg hq (hcx.trans h1.symm) with
            | inl h => exact e1 (cg_eq hc he h)
            | inr h =>

              apply e2
              apply cg_eq hc'q he
              obtain ⟨z, hz⟩ := cg_of_dvd h
              have h2 : (c:Int) + c' = q := zcast_eq hc'
              exact ⟨1 - z, lc2 h2 hz 1 (-1) (ring5 (c:Int) (c':Int) (e:Int) (q:Int) z
                (fun c d e q z => (d - e) - q * (1 - z))
                (fun c d e q z => 1 * ((c + d) - q) + (-1) * ((c + e - 0) - q * z)) rfl)⟩
      rw [S_congr hpt, S_add, S_beq_one hc, S_beq_one hc'q]; rfl

theorem qr_count {q h : Nat} (hq : IsPrime q) (hodd : q = 2 * h + 1) : cnt q (qr q) = h := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hq.1
  have h1 : S q (fun x => S q (fun e => ind (Nat.beq (e * e % q) x))) = q := by
    rw [S_swap, S_congr (fun e _ => S_beq_one (Nat.mod_lt (e * e) hq0)), S_const, zmul_one]
  rw [S_congr (fun x hx => root_count hq hodd hx), S_add, S_beq_one hq0, S_mul, ← cnt_S] at h1
  have h2 : (q:Int) = 2 * h + 1 := zcast_eq hodd
  apply zcast_inj
  apply zmul_left_cancel (a := 2) (by decide)
  generalize ((cnt q (qr q) : Nat) : Int) = k at h1 ⊢
  exact lc2 h1 h2 1 1 (ring3 k (q:Int) (h:Int) (fun k q h => 2 * k - 2 * h)
    (fun k q h => 1 * ((1 + 2 * k) - q) + 1 * (q - (2 * h + 1))) rfl)

theorem qr_or {q x y h : Nat} (hq : IsPrime q) (hodd : q = 2 * h + 1) (h4 : q % 4 = 3)
    (hx0 : 0 < x) (hy0 : 0 < y) (hxy : x + y = q) : qr q x = true ∨ qr q y = true := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hq.1

  obtain ⟨u, hu⟩ : ∃ u, u + 1 = q := by
    obtain ⟨u, hu⟩ := Nat.le.dest hq0
    exact ⟨u, by rw [← hu, Nat.add_comm]⟩
  have hud : ¬ q ∣ u := by
    intro ⟨t, ht⟩
    have h1 : q * 1 + 0 = q * t + 1 := by rw [← ht, hu, Nat.mul_one, Nat.add_zero]
    exact absurd (divmod_unique hq0 hq.1 h1).2 (by decide)
  have hneg : ∀ {a b : Nat}, b < q → a + b = q → u * a % q = b := by
    intro a b hb hab
    rw [← mod_of_lt hb]
    apply mod_eq_of_cg hq0
    have e1 : (u:Int) + 1 = q := zcast_eq hu
    have e2 : (a:Int) + b = q := zcast_eq hab
    exact ⟨a - 1, lc2 e1 e2 (a:Int) (-1) (ring4 (u:Int) (q:Int) (a:Int) (b:Int)
      (fun u q a b => (u * a - b) - q * (a - 1))
      (fun u q a b => a * ((u + 1) - q) + (-1) * ((a + b) - q)) rfl)⟩
  have hlt : ∀ i, i < q → u * i % q < q := fun i _ => Nat.mod_lt _ hq0
  have hone := all_one_of_sum
    (f := fun x => (qr q x).toNat + (qr q (u * x % q)).toNat + (Nat.beq 0 x).toNat) (n := q) ?_ ?_
  · have h1 := hone x (by rw [← hxy]; exact Nat.lt_add_of_pos_right hy0)
    have hyq : y < q := by rw [← hxy]; exact Nat.lt_add_of_pos_left hx0
    have h2 : (qr q x).toNat + (qr q y).toNat + (Nat.beq 0 x).toNat = 1 := by
      rw [← hneg hyq hxy]; exact h1
    rw [nbeq_ne (fun e => absurd hx0 (by rw [← e]; exact Nat.lt_irrefl 0))] at h2
    cases e1 : qr q x with
    | true => exact Or.inl rfl
    | false =>
      cases e2 : qr q y with
      | true => exact Or.inr rfl
      | false => rw [e1, e2] at h2; exact absurd h2 (by decide)
  · intro a ha
    show (qr q a).toNat + (qr q (u * a % q)).toNat + (Nat.beq 0 a).toNat ≤ 1
    by_cases a0 : a = 0
    · have e1 : u * 0 % q = 0 := mod_of_lt hq0
      rw [a0, e1]; exact Nat.le_refl 1
    · obtain ⟨b, hb⟩ := Nat.le.dest (Nat.le_of_lt ha)
      have hbq : b < q := by rw [← hb]; exact Nat.lt_add_of_pos_left (Nat.pos_of_ne_zero a0)
      rw [hneg hbq hb, nbeq_ne (fun e => a0 e.symm)]
      cases e1 : qr q a with
      | false => cases qr q b <;> decide
      | true =>
        cases e2 : qr q b with
        | false => decide
        | true => exact absurd (qr_not_both hq h4 ha hb e1 e2) id
  · have e1 : ∀ x : Nat, (((qr q x).toNat + (qr q (u * x % q)).toNat + (Nat.beq 0 x).toNat : Nat) : Int)
        = ind (qr q x) + ind (qr q (u * x % q)) + ind (Nat.beq 0 x) := by
      intro x
      rw [← ind_toNat, ← ind_toNat, ← ind_toNat]; rfl
    rw [S_congr (fun x _ => e1 x), S_add, S_add, S_beq_one hq0,
      S_perm hlt (mulmod_inj hq hud) (fun x => ind (qr q x)), ← cnt_S, qr_count hq hodd]
    have h2 : (q:Int) = 2 * h + 1 := zcast_eq hodd
    rw [h2]
    exact ring1 (h:Int) (fun h => h + h + 1) (fun h => 2 * h + 1) rfl

theorem qr_mul {q u x : Nat} (hq : IsPrime q) (hu : qr q u = true) (huq : u < q) (hx : x < q) :
    qr q (u * x % q) = qr q x := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hq.1
  obtain ⟨hu0, c, hcq, hc⟩ := qr_cg hu
  have hud : ¬ q ∣ u := fun h => hu0 (cg_eq (y := 0) huq hq0 (cg_of_dvd h))
  have hcd : ¬ q ∣ c := by
    intro h
    have h6 := (cg_of_dvd h).mul (cg_of_dvd h)
    exact hu0 (cg_eq (y := 0) huq hq0 (hc.symm.trans h6))
  have hux : Cg q ((u * x % q : Nat) : Int) ((u:Int) * x) := cg_mod q (u * x)
  apply bool_eq_of_iff
  constructor
  · intro h
    obtain ⟨h0, e, _, he⟩ := qr_cg h

    obtain ⟨d, _, hd⟩ := perm_surj (σ := fun i => c * i % q) (fun i _ => Nat.mod_lt _ hq0)
      (mulmod_inj hq hcd) (j := 1) hq.1
    have hd1 : Cg q ((c:Int) * d) 1 := by
      have h1 : Cg q ((c * d % q : Nat) : Int) ((c:Int) * d) := cg_mod q (c * d)
      have h2 : c * d % q = 1 := hd
      rw [h2] at h1; exact h1.symm
    apply qr_of_cg (c := d * e) hq0 hx
    · intro hx0
      apply h0; rw [hx0]; exact mod_of_lt hq0
    ·
      have h3 : Cg q (((d:Int) * d) * ((e:Int) * e)) (((d:Int) * d) * (((c:Int) * c) * x)) :=
        (Cg.refl q _).mul (he.trans (hux.trans (hc.symm.mul (Cg.refl q (x:Int)))))
      have h4 : Cg q ((((c:Int) * d) * ((c:Int) * d)) * x) ((1 * 1) * (x:Int)) :=
        (hd1.mul hd1).mul (Cg.refl q (x:Int))
      have e1 : (((d * e : Nat) : Int) * ((d * e : Nat) : Int)) = ((d:Int) * d) * ((e:Int) * e) :=
        ring2 (d:Int) (e:Int) (fun d e => (d * e) * (d * e)) (fun d e => (d * d) * (e * e)) rfl
      have e2 : ((d:Int) * d) * (((c:Int) * c) * x) = (((c:Int) * d) * ((c:Int) * d)) * x :=
        ring3 (d:Int) (c:Int) (x:Int) (fun d c x => (d * d) * ((c * c) * x))
          (fun d c x => ((c * d) * (c * d)) * x) rfl
      have e3 : (1 * 1) * (x:Int) = x := ring1 (x:Int) (fun x => (1 * 1) * x) (fun x => x) rfl
      rw [e1]
      rw [e2] at h3
      rw [e3] at h4
      exact h3.trans h4
  · intro h
    obtain ⟨h0, e, _, he⟩ := qr_cg h
    apply qr_of_cg (c := c * e) hq0 (Nat.mod_lt _ hq0)
    · intro h1
      have h2 : Cg q ((u * x : Nat) : Int) 0 := by
        have h3 := (cg_mod q (u * x)).symm
        rw [h1] at h3; exact h3
      cases prime_dvd_mul hq (dvd_of_cg h2) with
      | inl h => exact hud h
      | inr h => exact h0 (cg_eq (y := 0) hx hq0 (cg_of_dvd h))
    · have e1 : (((c * e : Nat) : Int) * ((c * e : Nat) : Int)) = ((c:Int) * c) * ((e:Int) * e) :=
        ring2 (c:Int) (e:Int) (fun d e => (d * e) * (d * e)) (fun d e => (d * d) * (e * e)) rfl
      rw [e1]
      exact (hc.mul he).trans hux.symm

noncomputable def qrDiff (q d : Nat) : Nat := cnt q (fun x => qr q x && qr q ((x + d) % q))

theorem qrDiff_sq {q d : Nat} (hq : IsPrime q) (hd : qr q d = true) (hdq : d < q) :
    qrDiff q d = qrDiff q 1 := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hq.1
  have hud : ¬ q ∣ d := fun h => (qr_root hd).1 (cg_eq (y := 0) hdq hq0 (cg_of_dvd h))
  have h1 := cnt_perm (σ := fun i => d * i % q) (fun i _ => Nat.mod_lt _ hq0) (mulmod_inj hq hud)
    (fun x => qr q x && qr q ((x + d) % q))
  have h2 : cnt q (fun i => qr q (d * i % q) && qr q ((d * i % q + d) % q)) = qrDiff q d := h1
  rw [← h2]
  apply cnt_congr
  intro i hi
  have e : (d * i % q + d) % q = d * ((i + 1) % q) % q := by
    rw [mod_add_mod hq0]
    apply mod_eq_of_cg hq0
    have h3 : Cg q ((d:Int) * ((i + 1 : Nat) : Int)) ((d:Int) * (((i + 1) % q : Nat) : Int)) :=
      (Cg.refl q _).mul (cg_mod q (i + 1)).symm
    exact h3
  rw [e, qr_mul hq hd hdq hi, qr_mul hq hd hdq (Nat.mod_lt _ hq0)]

theorem qrDiff_neg {q d e : Nat} (hq0 : 0 < q) (h : d + e = q) : qrDiff q d = qrDiff q e := by
  have h1 := cnt_rotate hq0 e (fun x => qr q x && qr q ((x + d) % q))
  have h2 : cnt q (fun x => qr q ((e + x) % q) && qr q (((e + x) % q + d) % q)) = qrDiff q d := h1
  rw [← h2]
  apply cnt_congr
  intro x hx
  have e1 : ((e + x) % q + d) % q = x := by
    rw [mod_add_mod hq0]
    apply mod_eq_of (q := 1) _ hx
    rw [Nat.mul_one, ← h, Nat.add_right_comm, Nat.add_comm e d]
  rw [e1, Nat.add_comm e x]
  cases qr q x <;> cases qr q ((x + e) % q) <;> rfl

theorem paley_diffset {q m : Nat} (hq : IsPrime q) (h : q = 4 * m + 3) :
    IsDiffSet q (qr q) (2 * m + 1) m := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hq.1
  have h4 : q % 4 = 3 := mod_eq_of h (by decide)
  have hodd : q = 2 * (2 * m + 1) + 1 := by
    rw [h]; exact zcast_inj (ring1 (m:Int) (fun m => 4 * m + 3) (fun m => 2 * (2 * m + 1) + 1) rfl)
  have hk := qr_count hq hodd
  have hconst : ∀ d, 0 < d → d < q → qrDiff q d = qrDiff q 1 := by
    intro d hd0 hdq
    obtain ⟨e, he⟩ := Nat.le.dest (Nat.le_of_lt hdq)
    have he0 : 0 < e := by
      apply Nat.pos_of_ne_zero
      intro e0; rw [e0, Nat.add_zero] at he; exact absurd hdq (by rw [he]; exact Nat.lt_irrefl q)
    cases qr_or hq hodd h4 hd0 he0 he with
    | inl h1 => exact qrDiff_sq hq h1 hdq
    | inr h1 =>
      rw [qrDiff_neg hq0 he]
      exact qrDiff_sq hq h1 (by rw [← he]; exact Nat.lt_add_of_pos_left hd0)
  have hD : IsDiffSet q (qr q) (2 * m + 1) (qrDiff q 1) := ⟨hk, hconst⟩
  have hdes := diffset_design hD
  have hdeg : deg (cyc q (qr q)) q 0 = 2 * m + 1 := by
    rw [← hk, ← cnt_rotate hq0 0 (qr q)]; rfl
  have h1 := point_identityZ hdes hq0
  rw [hdeg] at h1
  have h2 : (q:Int) = 4 * m + 3 := zcast_eq h
  rw [h2] at h1
  have h3 : ((2 * m + 1 : Nat) : Int) = 2 * m + 1 := rfl
  rw [h3] at h1
  have h5 : qrDiff q 1 = m := by
    apply zcast_inj
    generalize ((qrDiff q 1 : Nat) : Int) = l at h1 ⊢
    have hne : (2 * (2 * m + 1) : Int) ≠ 0 := by
      have : (2 * (2 * m + 1) : Int) = ((2 * (2 * m + 1) : Nat) : Int) := rfl
      rw [this]; exact zcast_ne_zero (Nat.mul_pos (by decide) (Nat.succ_pos _))
    apply zmul_left_cancel hne
    exact lc1 h1 (-1) (ring2 (m:Int) l
      (fun m l => 2 * (2 * m + 1) * l - 2 * (2 * m + 1) * m)
      (fun m l => (-1) * ((2 * m + 1) * (2 * m + 1) - (2 * m + 1 + l * (4 * m + 3 - 1)))) rfl)
  rw [h5] at hD; exact hD

theorem paley_design {q m : Nat} (hq : IsPrime q) (h : q = 4 * m + 3) :
    IsBIBD (cyc q (qr q)) q q (2 * m + 1) (2 * m + 1) m where
  toIs2Design := diffset_design (paley_diffset hq h)
  deg_eq := fun p _ => by
    have hq0 : 0 < q := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hq.1
    rw [← (paley_diffset hq h).size, ← cnt_rotate hq0 p (qr q)]; rfl

theorem paley_hadamard {q : Nat} (hq : IsPrime q) (h4 : q % 4 = 3) :
    IsHadamard (border (cyc q (qr q))) (q + 1) ∧ IsNormalized (border (cyc q (qr q))) (q + 1) := by
  obtain ⟨m, hm⟩ := mod_spec q 4
  rw [h4] at hm
  have h := paley_design hq hm
  rw [hm] at h ⊢
  exact hadamard_of_design h

theorem paley_three_design {q m : Nat} (hq : IsPrime q) (h : q = 4 * m + 3) :
    IsTDesign (threeA (border (cyc q (qr q))) q) (q + 1) (q + q) 3 (2 * m + 2) m := by
  have h4 : q % 4 = 3 := mod_eq_of h (by decide)
  have h1 := paley_hadamard hq h4
  rw [h] at h1 ⊢
  exact three_design_of_hadamard h1.1 h1.2.1

theorem exists_prime_three : ∀ N n, n < N → n % 4 = 3 → ∃ q, IsPrime q ∧ q % 4 = 3 ∧ q ∣ n
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | N+1, n, hn, h3 => by
    obtain ⟨t, ht⟩ := mod_spec n 4
    rw [h3] at ht
    have h2 : 2 ≤ n := by rw [ht]; exact Nat.le_trans (by decide) (Nat.le_add_left 3 (4 * t))
    obtain ⟨p, hp, c, hc⟩ := exists_prime_dvd (n+1) n (Nat.lt_succ_self n) h2
    obtain ⟨a, ha⟩ := mod_spec p 4
    obtain ⟨b, hb⟩ := mod_spec c 4
    have hp4 := Nat.mod_lt p (show 0 < 4 by decide)
    have hc4 := Nat.mod_lt c (show 0 < 4 by decide)

    have key : (p % 4) * (c % 4) % 4 = 3 := by
      rw [← h3]
      apply mod_eq_of_cg (by decide)
      rw [hc]
      exact (cg_mod 4 p).mul (cg_mod 4 c)
    by_cases h1 : p % 4 = 3
    · exact ⟨p, hp, h1, c, hc⟩
    · have hc3 : c % 4 = 3 := by
        generalize p % 4 = r at key hp4 h1
        generalize c % 4 = s at key hc4
        cases r with
        | zero => rw [Nat.zero_mul] at key; exact absurd key (by decide)
        | succ r =>
          cases r with
          | zero => rw [Nat.zero_add, Nat.one_mul, mod_of_lt hc4] at key; exact key
          | succ r =>
            cases r with
            | zero =>
              cases s with
              | zero => exact absurd key (by decide)
              | succ s =>
                cases s with
                | zero => exact absurd key (by decide)
                | succ s =>
                  cases s with
                  | zero => exact absurd key (by decide)
                  | succ s =>
                    cases s with
                    | zero => rfl
                    | succ s =>
                      exact absurd hc4 (Nat.not_lt_of_le (Nat.le_add_left 4 s))
            | succ r =>
              cases r with
              | zero => exact absurd rfl h1
              | succ r => exact absurd hp4 (Nat.not_lt_of_le (Nat.le_add_left 4 r))
      have hc0 : 0 < c := by
        apply Nat.pos_of_ne_zero
        intro e; rw [e] at hc3; exact absurd hc3 (by decide)
      have hlt : c < N := by
        apply Nat.lt_of_lt_of_le _ (Nat.le_of_lt_succ hn)
        rw [hc]
        have h5 : 1 * c < p * c := Nat.mul_lt_mul_of_pos_right hp.1 hc0
        rw [Nat.one_mul] at h5; exact h5
      obtain ⟨q, hq, hq4, d, hd⟩ := exists_prime_three N c hlt hc3
      refine ⟨q, hq, hq4, p * d, ?_⟩
      rw [hc, hd, ← nmul_assoc, ← nmul_assoc, Nat.mul_comm p q]

theorem primes_three_unbounded (N : Nat) : ∃ q, N < q ∧ IsPrime q ∧ q % 4 = 3 := by
  obtain ⟨f, hf⟩ := Nat.le.dest (fact_pos N)
  have hf' : fact N = f + 1 := by rw [← hf]; exact Nat.add_comm _ _
  obtain ⟨q, hq, hq4, c, hc⟩ := exists_prime_three (4 * f + 3 + 1) (4 * f + 3) (Nat.lt_succ_self _)
    (mod_eq_of rfl (by decide))
  refine ⟨q, Nat.lt_of_not_le (fun hle => ?_), hq, hq4⟩
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hq.1
  obtain ⟨a, ha⟩ := dvd_fact hq0 N hle
  have h1 : q * c + 1 = q * (4 * a) + 0 := by
    rw [← hc, Nat.add_zero, ← nmul_assoc, Nat.mul_comm q 4, nmul_assoc, ← ha, hf']; rfl
  exact absurd (divmod_unique hq.1 hq0 h1).2 (by decide)

theorem paley_unbounded (N : Nat) : ∃ n, N < n ∧ 4 ∣ n ∧ (∃ H, IsHadamard H n) ∧
    ∃ q, IsPrime q ∧ n = q + 1 := by
  obtain ⟨q, hN, hq, h4⟩ := primes_three_unbounded N
  obtain ⟨m, hm⟩ := mod_spec q 4
  rw [h4] at hm
  exact ⟨q + 1, Nat.lt_succ_of_lt hN, ⟨m + 1, by rw [hm]; rfl⟩, ⟨_, (paley_hadamard hq h4).1⟩,
    q, hq, rfl⟩

theorem paley_examples : Is2Design (cyc 3 (qr 3)) 3 3 1 0 ∧ Is2Design (cyc 7 (qr 7)) 7 7 3 1 ∧
    Is2Design (cyc 11 (qr 11)) 11 11 5 2 ∧ Is2Design (cyc 19 (qr 19)) 19 19 9 4 ∧
    Is2Design (cyc 23 (qr 23)) 23 23 11 5 :=
  ⟨(paley_design (m := 0) (primeB_spec rfl) rfl).toIs2Design,
    (paley_design (m := 1) (primeB_spec rfl) rfl).toIs2Design,
    (paley_design (m := 2) (primeB_spec rfl) rfl).toIs2Design,
    (paley_design (m := 4) (primeB_spec rfl) rfl).toIs2Design,
    (paley_design (m := 5) (primeB_spec rfl) rfl).toIs2Design⟩

end DesignKit
