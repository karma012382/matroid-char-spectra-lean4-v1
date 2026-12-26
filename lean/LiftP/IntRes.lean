import LiftP.Chart
set_option genInjectivity false
set_option genCtorIdx false
namespace LiftP
open DesignKit

theorem zsub0 (a : Int) : a - 0 = a := by cases a <;> rfl

theorem cg_zero_iff_l {p : Nat} {a : Int} (h : (p : Int) ∣ a) : Cg p a 0 := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, by rw [zsub0]; exact hc⟩
theorem cg_zero_iff_r {p : Nat} {a : Int} (h : Cg p a 0) : (p : Int) ∣ a := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, by rw [← zsub0 a]; exact hc⟩

def resNeg (p : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => p - (r+1)

def resN (p : Nat) : Int → Nat
  | .ofNat n => n % p
  | .negSucc n => resNeg p ((n+1) % p)

theorem resN_spec {p : Nat} (hp : 0 < p) : ∀ a : Int, Cg p a (resN p a) ∧ resN p a < p
  | .ofNat n => ⟨(cg_mod p n).symm, Nat.mod_lt n hp⟩
  | .negSucc n => by
    obtain ⟨t, ht⟩ := mod_spec (n+1) p
    have hr : (n+1) % p < p := Nat.mod_lt _ hp
    show Cg p (-(((n+1 : Nat) : Int))) (resNeg p ((n+1) % p)) ∧ resNeg p ((n+1) % p) < p
    revert ht hr
    generalize (n+1) % p = r
    intro ht hr
    have hZ : ((n+1 : Nat) : Int) = (p:Int) * (t:Int) + (r:Int) := zcast_eq ht
    cases r with
    | zero =>
      refine ⟨⟨-(t:Int), ?_⟩, hp⟩
      exact lc1 hZ (-1) (ring3 ((n+1 : Nat) : Int) (p:Int) (t:Int)
        (fun N p t => (-N - 0) - p * -t) (fun N p t => (-1) * (N - (p * t + 0))) rfl)
    | succ r =>
      refine ⟨⟨-(t:Int) - 1, ?_⟩, Nat.sub_lt hp (Nat.succ_pos r)⟩
      show -(((n+1 : Nat) : Int)) - ((p - (r+1) : Nat) : Int) = (p:Int) * (-(t:Int) - 1)
      rw [zcast_sub (Nat.le_of_lt hr)]
      exact lc1 hZ (-1) (ring4 ((n+1 : Nat) : Int) (p:Int) (t:Int) ((r+1 : Nat) : Int)
        (fun N p t r => (-N - (p - r)) - p * (-t - 1)) (fun N p t r => (-1) * (N - (p * t + r))) rfl)

theorem le_of_dvd' {p m : Nat} (hm : 0 < m) (h : p ∣ m) : p ≤ m := by
  obtain ⟨c, hc⟩ := h
  cases c with
  | zero => rw [hc] at hm; exact absurd hm (Nat.lt_irrefl 0)
  | succ c => rw [hc]; exact Nat.le_add_left p (p * c)

def dvdB (p : Nat) (a : Int) : Bool := Nat.beq (resN p a) 0

theorem dvdB_true {p : Nat} (hp : 0 < p) {a : Int} (h : dvdB p a = true) : Cg p a 0 := by
  have e : resN p a = 0 := Nat.eq_of_beq_eq_true h
  have s := (resN_spec hp a).1
  rw [e] at s; exact s

theorem dvdB_false {p : Nat} (hp : 0 < p) {a : Int} (h : dvdB p a = false) : ¬ Cg p a 0 := by
  intro hz
  have s := resN_spec hp a
  have hne : resN p a ≠ 0 := Nat.ne_of_beq_eq_false h
  have hc : Cg p (resN p a : Int) 0 := Cg.trans (Cg.symm s.1) hz
  have hd := dvd_of_cg hc
  have hpos : 0 < resN p a := Nat.pos_of_ne_zero hne
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le s.2 (le_of_dvd' hpos hd))

theorem cg_zero_add {p : Nat} {a b : Int} (ha : Cg p a 0) (hb : Cg p b 0) : Cg p (a + b) 0 := by
  have h := Cg.add ha hb
  rw [zadd_zero] at h; exact h
theorem cg_zero_mul {p : Nat} {a : Int} (b : Int) (ha : Cg p a 0) : Cg p (b * a) 0 := by
  have h := Cg.mul (Cg.refl p b) ha
  rw [zmul_zero] at h; exact h

theorem resP_prime {p : Nat} (hp : IsPrime p) (a b : Int) (h : Cg p (a * b) 0) : Cg p a 0 ∨ Cg p b 0 := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hp.1
  have sa := (resN_spec hp0 a).1
  have sb := (resN_spec hp0 b).1
  have huv : Cg p ((resN p a * resN p b : Nat) : Int) 0 := Cg.trans (Cg.symm (Cg.mul sa sb)) h
  cases prime_dvd_mul hp (dvd_of_cg huv) with
  | inl hu => exact Or.inl (Cg.trans sa (cg_of_dvd hu))
  | inr hv => exact Or.inr (Cg.trans sb (cg_of_dvd hv))

theorem resP_inv {p : Nat} (hp : IsPrime p) (a : Int) (h : ¬ Cg p a 0) : ∃ b : Int, Cg p (a * b - 1) 0 := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hp.1
  have s := resN_spec hp0 a
  have hu : ¬ p ∣ resN p a := fun hd => h (Cg.trans s.1 (cg_of_dvd hd))
  have h1 : 1 < p := hp.1
  obtain ⟨i, hi, e⟩ := perm_surj (n := p) (σ := fun i => resN p a * i % p)
    (fun i _ => Nat.mod_lt _ hp0) (fun i j hi hj e => mulmod_inj hp hu i j hi hj e) h1
  have e' : (resN p a * i) % p = 1 % p := by rw [e, mod_of_lt h1]
  have c1 : Cg p ((resN p a * i : Nat) : Int) ((1 : Nat) : Int) := cg_of_mod_eq e'
  have c2 : Cg p (a * (i : Int)) 1 := Cg.trans (Cg.mul s.1 (Cg.refl p (i : Int))) c1
  obtain ⟨z, hz⟩ := c2
  exact ⟨(i : Int), z, by rw [zsub0]; exact hz⟩

theorem resP_one {p : Nat} (hp : IsPrime p) : ¬ Cg p 1 0 := by
  intro h
  have hd := dvd_of_cg (a := 1) h
  exact Nat.lt_irrefl 1 (Nat.lt_of_lt_of_le hp.1 (le_of_dvd' (Nat.succ_pos 0) hd))

def resP (p : Nat) (hp : IsPrime p) : Res intCR where
  Z a := Cg p a 0
  Z0 := Cg.refl p 0
  Zadd a b ha hb := cg_zero_add ha hb
  Zmul a b ha := cg_zero_mul b ha
  Zprime a b h := resP_prime hp a b h
  Zem a := by
    have hp0 : 0 < p := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hp.1
    cases hb : dvdB p a with
    | true => exact Or.inl (dvdB_true hp0 hb)
    | false => exact Or.inr (dvdB_false hp0 hb)
  Zinv a h := resP_inv hp a h
  Z1 := resP_one hp

theorem resP_Z {p : Nat} (hp : IsPrime p) (a : Int) : (resP p hp).Z a = Cg p a 0 := rfl

structure DField (K : Type) extends CR K where
  dec : ∀ a : K, a = zero ∨ a ≠ zero
  inv : ∀ a : K, a ≠ zero → ∃ b, mul a b = one
  one_ne : one ≠ zero

section
variable {K : Type} (F : DField K)

theorem DField.mul_eq_zero {a b : K} (h : F.mul a b = F.zero) : a = F.zero ∨ b = F.zero := by
  cases F.dec a with
  | inl ha => exact Or.inl ha
  | inr ha =>
    obtain ⟨c, hc⟩ := F.inv a ha
    refine Or.inr ?_
    have e : b = F.mul (F.mul a c) b := by rw [hc, F.toCR.one_mul]
    rw [e, F.toCR.mul_comm a c, F.toCR.mul_assoc, h, F.toCR.mul_zero]

def DField.res : Res F.toCR where
  Z a := a = F.zero
  Z0 := rfl
  Zadd a b ha hb := by rw [ha, hb]; exact F.toCR.add_zero _
  Zmul a b ha := by rw [ha]; exact F.toCR.mul_zero _
  Zprime a b h := F.mul_eq_zero h
  Zem a := F.dec a
  Zinv a h := by
    obtain ⟨b, hb⟩ := F.inv a h
    exact ⟨b, by show F.toCR.add (F.mul a b) (F.toCR.neg F.one) = F.zero; rw [hb]; exact F.toCR.add_neg _⟩
  Z1 := F.one_ne

end

end LiftP
