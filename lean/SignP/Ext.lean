import SignP.Fields
set_option genInjectivity false
set_option genCtorIdx false
namespace SignP
open LiftP DesignKit

structure Tr (K : Type) where
  x : K
  y : K
  z : K

theorem Tr.ext' {K : Type} {u v : Tr K} (hx : u.x = v.x) (hy : u.y = v.y) (hz : u.z = v.z) : u = v := by
  cases u; cases v; cases hx; cases hy; cases hz; rfl

def tmul {A : Type} (o : Op A) (a b : A) (u v : Tr A) : Tr A :=
  ⟨o.add (o.mul u.x v.x) (o.mul a (o.add (o.mul u.y v.z) (o.mul u.z v.y))),
   o.add (o.add (o.mul u.x v.y) (o.mul u.y v.x))
     (o.add (o.mul b (o.add (o.mul u.y v.z) (o.mul u.z v.y))) (o.mul a (o.mul u.z v.z))),
   o.add (o.add (o.add (o.mul u.x v.z) (o.mul u.y v.y)) (o.mul u.z v.x)) (o.mul b (o.mul u.z v.z))⟩
def tadd {A : Type} (o : Op A) (u v : Tr A) : Tr A := ⟨o.add u.x v.x, o.add u.y v.y, o.add u.z v.z⟩
def tneg {A : Type} (o : Op A) (u : Tr A) : Tr A := ⟨o.neg u.x, o.neg u.y, o.neg u.z⟩

section
variable {K : Type} (S : CR K)
def tE (i : Nat) : Tr E := ⟨.v (3*i+2), .v (3*i+3), .v (3*i+4)⟩
def flatT {R : Type} : List (Tr R) → List R
  | [] => []
  | u :: l => u.x :: u.y :: u.z :: flatT l
def envT (a b : K) (l : List (Tr K)) : Nat → K := envR S.zero (a :: b :: flatT l)

theorem t_assoc (a b : K) (u v w : Tr K) : tmul S.op a b (tmul S.op a b u v) w = tmul S.op a b u (tmul S.op a b v w) :=
  Tr.ext'
    (ringR S (envT S a b [u, v, w]) (tmul eop (.v 0) (.v 1) (tmul eop (.v 0) (.v 1) (tE 0) (tE 1)) (tE 2)).x
      (tmul eop (.v 0) (.v 1) (tE 0) (tmul eop (.v 0) (.v 1) (tE 1) (tE 2))).x (by decide +kernel))
    (ringR S (envT S a b [u, v, w]) (tmul eop (.v 0) (.v 1) (tmul eop (.v 0) (.v 1) (tE 0) (tE 1)) (tE 2)).y
      (tmul eop (.v 0) (.v 1) (tE 0) (tmul eop (.v 0) (.v 1) (tE 1) (tE 2))).y (by decide +kernel))
    (ringR S (envT S a b [u, v, w]) (tmul eop (.v 0) (.v 1) (tmul eop (.v 0) (.v 1) (tE 0) (tE 1)) (tE 2)).z
      (tmul eop (.v 0) (.v 1) (tE 0) (tmul eop (.v 0) (.v 1) (tE 1) (tE 2))).z (by decide +kernel))
theorem t_comm (a b : K) (u v : Tr K) : tmul S.op a b u v = tmul S.op a b v u :=
  Tr.ext'
    (ringR S (envT S a b [u, v]) (tmul eop (.v 0) (.v 1) (tE 0) (tE 1)).x (tmul eop (.v 0) (.v 1) (tE 1) (tE 0)).x (by decide +kernel))
    (ringR S (envT S a b [u, v]) (tmul eop (.v 0) (.v 1) (tE 0) (tE 1)).y (tmul eop (.v 0) (.v 1) (tE 1) (tE 0)).y (by decide +kernel))
    (ringR S (envT S a b [u, v]) (tmul eop (.v 0) (.v 1) (tE 0) (tE 1)).z (tmul eop (.v 0) (.v 1) (tE 1) (tE 0)).z (by decide +kernel))
theorem t_add (a b : K) (u v w : Tr K) :
    tmul S.op a b u (tadd S.op v w) = tadd S.op (tmul S.op a b u v) (tmul S.op a b u w) :=
  Tr.ext'
    (ringR S (envT S a b [u, v, w]) (tmul eop (.v 0) (.v 1) (tE 0) (tadd eop (tE 1) (tE 2))).x
      (tadd eop (tmul eop (.v 0) (.v 1) (tE 0) (tE 1)) (tmul eop (.v 0) (.v 1) (tE 0) (tE 2))).x (by decide +kernel))
    (ringR S (envT S a b [u, v, w]) (tmul eop (.v 0) (.v 1) (tE 0) (tadd eop (tE 1) (tE 2))).y
      (tadd eop (tmul eop (.v 0) (.v 1) (tE 0) (tE 1)) (tmul eop (.v 0) (.v 1) (tE 0) (tE 2))).y (by decide +kernel))
    (ringR S (envT S a b [u, v, w]) (tmul eop (.v 0) (.v 1) (tE 0) (tadd eop (tE 1) (tE 2))).z
      (tadd eop (tmul eop (.v 0) (.v 1) (tE 0) (tE 1)) (tmul eop (.v 0) (.v 1) (tE 0) (tE 2))).z (by decide +kernel))

def TCR (a b : K) : CR (Tr K) where
  add := tadd S.op
  mul := tmul S.op a b
  neg := tneg S.op
  zero := ⟨S.zero, S.zero, S.zero⟩
  one := ⟨S.one, S.zero, S.zero⟩
  ofInt n := ⟨S.ofInt n, S.zero, S.zero⟩
  add_assoc u v w := Tr.ext' (S.add_assoc _ _ _) (S.add_assoc _ _ _) (S.add_assoc _ _ _)
  add_comm u v := Tr.ext' (S.add_comm _ _) (S.add_comm _ _) (S.add_comm _ _)
  add_zero u := Tr.ext' (S.add_zero _) (S.add_zero _) (S.add_zero _)
  add_neg u := Tr.ext' (S.add_neg _) (S.add_neg _) (S.add_neg _)
  mul_assoc := t_assoc S a b
  mul_comm := t_comm S a b
  mul_one u := Tr.ext'
    (by show S.add (S.mul u.x S.one) (S.mul a (S.add (S.mul u.y S.zero) (S.mul u.z S.zero))) = u.x
        rw [S.mul_zero, S.mul_zero, S.add_zero, S.mul_zero, S.mul_one, S.add_zero])
    (by show S.add (S.add (S.mul u.x S.zero) (S.mul u.y S.one))
          (S.add (S.mul b (S.add (S.mul u.y S.zero) (S.mul u.z S.zero))) (S.mul a (S.mul u.z S.zero))) = u.y
        rw [S.mul_zero, S.mul_zero, S.mul_zero, S.add_zero, S.mul_zero, S.mul_zero, S.mul_one, S.zero_add, S.add_zero, S.add_zero])
    (by show S.add (S.add (S.add (S.mul u.x S.zero) (S.mul u.y S.zero)) (S.mul u.z S.one)) (S.mul b (S.mul u.z S.zero)) = u.z
        rw [S.mul_zero, S.mul_zero, S.mul_zero, S.mul_zero, S.mul_one, S.add_zero, S.add_zero, S.zero_add])
  mul_add := t_add S a b
  ofInt_add m n := Tr.ext' (S.ofInt_add m n) (S.add_zero _).symm (S.add_zero _).symm
  ofInt_mul m n := Tr.ext'
    (by show S.ofInt (m * n) = S.add (S.mul (S.ofInt m) (S.ofInt n)) (S.mul a (S.add (S.mul S.zero S.zero) (S.mul S.zero S.zero)))
        rw [S.mul_zero, S.add_zero, S.mul_zero, S.add_zero, S.ofInt_mul])
    (by show S.zero = S.add (S.add (S.mul (S.ofInt m) S.zero) (S.mul S.zero (S.ofInt n)))
          (S.add (S.mul b (S.add (S.mul S.zero S.zero) (S.mul S.zero S.zero))) (S.mul a (S.mul S.zero S.zero)))
        rw [S.mul_zero, S.mul_zero, S.zero_mul, S.add_zero, S.mul_zero, S.mul_zero, S.add_zero, S.add_zero])
    (by show S.zero = S.add (S.add (S.add (S.mul (S.ofInt m) S.zero) (S.mul S.zero S.zero)) (S.mul S.zero (S.ofInt n))) (S.mul b (S.mul S.zero S.zero))
        rw [S.mul_zero, S.mul_zero, S.zero_mul, S.mul_zero, S.add_zero, S.add_zero, S.add_zero])
  ofInt_one := Tr.ext' S.ofInt_one rfl rfl

end

theorem dvd_le {d n : Nat} (hn : 0 < n) (h : d ∣ n) : d ≤ n := le_of_dvd' hn h

def trialB (p : Nat) : Nat → Bool
  | 0 => true
  | d+1 => (Nat.ble d 1 || !Nat.beq (p % d) 0) && trialB p d
theorem trialB_spec {p : Nat} : ∀ {n}, trialB p n = true → ∀ d, 2 ≤ d → d < n → p % d ≠ 0
  | 0, _, d, _, h => absurd h (Nat.not_lt_zero d)
  | n+1, h, d, h2, hd => by
    have h1 := andT h
    cases lt_cases_succ hd with
    | inl hl => exact trialB_spec h1.2 d h2 hl
    | inr e =>
      subst e
      cases orT h1.1 with
      | inl hb => exact absurd (Nat.le_of_ble_eq_true hb) (Nat.not_le_of_lt h2)
      | inr hb => exact beqF hb
theorem prime_of {p : Nat} (h2 : 2 ≤ p) (h : trialB p p = true) : IsPrime p := by
  refine ⟨h2, fun d hd => ?_⟩
  have hp : 0 < p := Nat.lt_of_lt_of_le (Nat.succ_pos 1) h2
  have hle := dvd_le hp hd
  obtain ⟨c, hc⟩ := hd
  cases Nat.eq_or_lt_of_le hle with
  | inl e => exact Or.inr e
  | inr hl =>
    cases Nat.lt_or_ge 1 d with
    | inl h1 =>
      refine absurd ?_ (trialB_spec h d h1 hl)
      have : Cg d (p : Int) 0 := ⟨(c : Int), by rw [zsub0, hc]; rfl⟩
      have h3 := cg_eq (Nat.mod_lt p (Nat.lt_of_succ_lt h1)) (Nat.lt_of_succ_lt h1) (Cg.trans (cg_mod d p) this)
      exact h3
    | inr h1 =>
      cases Nat.eq_or_lt_of_le h1 with
      | inl e => exact Or.inl e
      | inr h0 =>
        have e0 : d = 0 := Nat.le_antisymm (Nat.le_of_lt_succ h0) (Nat.zero_le _)
        rw [e0, Nat.zero_mul] at hc
        rw [hc] at hp; exact absurd hp (Nat.lt_irrefl 0)

theorem p2 : IsPrime 2 := prime_of (by decide) (by decide +kernel)
theorem p3 : IsPrime 3 := prime_of (by decide) (by decide +kernel)
theorem p5 : IsPrime 5 := prime_of (by decide) (by decide +kernel)

theorem fin_all {p : Nat} {P : Fin p → Prop} (g : Nat → Bool) (h : allN g p = true) (hg : ∀ x : Fin p, g x.val = true → P x) :
    ∀ x, P x := fun x => hg x (allN_spec h x.val x.isLt)

def nrB (p : Nat) (a w : Nat) : Bool := !dvdB p ((w : Int) * w + -(w : Int) - a)
theorem nr_of {p : Nat} (hp : IsPrime p) (a : Nat) (h : allN (nrB p a) p = true) :
    ∀ w, fw (Zp p hp) w ≠ pi' (ppos hp) (a : Int) := by
  refine fin_all (nrB p a) h (fun w hw e => ?_)
  refine dvdB_false (ppos hp) (notT hw) ?_
  have e1 : fw (Zp p hp) w = pi' (ppos hp) ((w.val : Int) * w.val + -(w.val : Int)) := by
    show zadd' (ppos hp) (zmul' (ppos hp) w w) (zneg' (ppos hp) w) = _
    have h1 : w = pi' (ppos hp) (w.val : Int) := (pi_val (ppos hp) w).symm
    rw [h1, zmul_pi, zneg_pi, zadd_pi, ← h1]
  rw [e1] at e
  exact cg_sub0 (pi_cg (ppos hp) e)
where
  cg_sub0 {q : Nat} {a b : Int} (h : Cg q a b) : Cg q (a - b) 0 := by
    obtain ⟨c, hc⟩ := h; exact ⟨c, by rw [zsub0]; exact hc⟩

def F9 : DField (Pr (Fin 3)) := QExt (Zp 3 p3) (pi' (ppos p3) (1 : Nat)) (nr_of p3 1 (by decide +kernel))

def F25 : DField (Pr (Fin 5)) := QExt (Zp 5 p5) (pi' (ppos p5) (4 : Nat)) (nr_of p5 4 (by decide +kernel))

theorem F9_card : HasCard (Pr (Fin 3)) 9 := pair_card (Zp_card p3)
theorem F25_card : HasCard (Pr (Fin 5)) 25 := pair_card (Zp_card p5)
theorem F9_char : F9.ofInt 3 = F9.zero := Pr.ext' (Zp_char p3) rfl
theorem F25_char : F25.ofInt 5 = F25.zero := Pr.ext' (Zp_char p5) rfl

def T8 : CR (Tr (Fin 2)) := TCR (ZpCR (ppos p2)) (pi' (ppos p2) 1) (pi' (ppos p2) 1)
theorem fin2 (x : Fin 2) : x = pi' (ppos p2) 0 ∨ x = pi' (ppos p2) 1 := by
  cases lt2 x.isLt with
  | inl h => exact Or.inl (Fin.eq_of_val_eq h)
  | inr h => exact Or.inr (Fin.eq_of_val_eq h)
where
  lt2 {r : Nat} (h : r < 2) : r = 0 ∨ r = 1 := match r, h with
    | 0, _ => Or.inl rfl
    | 1, _ => Or.inr rfl
    | r+2, h => absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)) (Nat.not_lt_zero r)
def b8 (a b c : Int) : Tr (Fin 2) := ⟨pi' (ppos p2) a, pi' (ppos p2) b, pi' (ppos p2) c⟩
theorem el8 (u : Tr (Fin 2)) : (u = b8 0 0 0 ∨ u = b8 1 0 0 ∨ u = b8 0 1 0 ∨ u = b8 1 1 0) ∨
    (u = b8 0 0 1 ∨ u = b8 1 0 1 ∨ u = b8 0 1 1 ∨ u = b8 1 1 1) := by
  cases u with
  | mk x y z =>
    cases fin2 x with
    | inl hx => cases fin2 y with
      | inl hy => cases fin2 z with
        | inl hz => rw [hx, hy, hz]; exact Or.inl (Or.inl rfl)
        | inr hz => rw [hx, hy, hz]; exact Or.inr (Or.inl rfl)
      | inr hy => cases fin2 z with
        | inl hz => rw [hx, hy, hz]; exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
        | inr hz => rw [hx, hy, hz]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | inr hx => cases fin2 y with
      | inl hy => cases fin2 z with
        | inl hz => rw [hx, hy, hz]; exact Or.inl (Or.inr (Or.inl rfl))
        | inr hz => rw [hx, hy, hz]; exact Or.inr (Or.inr (Or.inl rfl))
      | inr hy => cases fin2 z with
        | inl hz => rw [hx, hy, hz]; exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
        | inr hz => rw [hx, hy, hz]; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

def F8 : DField (Tr (Fin 2)) where
  toCR := T8
  dec u := by
    rcases el8 u with (h | h | h | h) | (h | h | h | h) <;> rw [h]
    · exact Or.inl rfl
    all_goals exact Or.inr (fun e => by
      have h1 := congrArg (fun u : Tr (Fin 2) => (u.x.val, u.y.val, u.z.val)) e
      exact absurd h1 (by decide +kernel))
  inv u hu := by
    rcases el8 u with (h | h | h | h) | (h | h | h | h) <;> rw [h] at hu ⊢
    · exact absurd rfl hu
    · exact ⟨b8 1 0 0, rfl⟩
    · exact ⟨b8 1 0 1, rfl⟩
    · exact ⟨b8 0 1 1, rfl⟩
    · exact ⟨b8 1 1 1, rfl⟩
    · exact ⟨b8 0 1 0, rfl⟩
    · exact ⟨b8 1 1 0, rfl⟩
    · exact ⟨b8 0 0 1, rfl⟩
  one_ne e := by
    have h1 := congrArg (fun u : Tr (Fin 2) => u.x.val) e
    exact absurd h1 (by decide +kernel)

def e8 (i : Nat) : Tr (Fin 2) := b8 (i % 2 : Nat) (i / 2 % 2 : Nat) (i / 4 : Nat)
def c8 (u : Tr (Fin 2)) : Nat := u.x.val + 2 * u.y.val + 4 * u.z.val
theorem F8_card : HasCard (Tr (Fin 2)) 8 := by
  refine ⟨e8, fun i j hi hj h => ?_, fun u => ?_⟩
  · have k : ∀ i, i < 8 → c8 (e8 i) = i := fun i hi =>
      Nat.eq_of_beq_eq_true (allN_spec (g := fun i => Nat.beq (c8 (e8 i)) i) (n := 8) (by decide +kernel) i hi)
    rw [← k i hi, ← k j hj, h]
  · rcases el8 u with (h | h | h | h) | (h | h | h | h) <;> rw [h]
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩
    · exact ⟨3, by decide, rfl⟩
    · exact ⟨4, by decide, rfl⟩
    · exact ⟨5, by decide, rfl⟩
    · exact ⟨6, by decide, rfl⟩
    · exact ⟨7, by decide, rfl⟩

theorem F8_char : F8.ofInt 2 = F8.zero := Tr.ext' (Zp_char p2) rfl rfl

structure Red {R K : Type} (S : Op R) (F : DField K) where
  f : R → K
  hom : IsHom S F.toCR.op f
  z : R → Bool
  zt : ∀ {a}, z a = true → f a = F.zero
  zf : ∀ {a}, z a = false → f a ≠ F.zero

section
variable {p : Nat} (hp : IsPrime p)

def redZ : Red intCR.op (Zp p hp) where
  f := pi' (ppos hp)
  hom := ⟨fun a b => (zadd_pi (ppos hp) a b).symm, fun a b => (zmul_pi (ppos hp) a b).symm, fun a => (zneg_pi (ppos hp) a).symm⟩
  z := dvdB p
  zt h := pi_eq (ppos hp) (dvdB_true (ppos hp) h)
  zf h e := dvdB_false (ppos hp) h (pi_cg (ppos hp) e)

def redQ (a : Nat) (h : ∀ w, fw (Zp p hp) w ≠ pi' (ppos hp) (a : Int)) :
    Red (QCR intCR (a : Int)).op (QExt (Zp p hp) (pi' (ppos hp) (a : Int)) h) where
  f u := ⟨pi' (ppos hp) u.x, pi' (ppos hp) u.y⟩
  hom := by
    have H := (redZ hp).hom
    refine ⟨fun u v => Pr.ext' (H.add _ _) (H.add _ _), fun u v => Pr.ext' ?_ ?_, fun u => Pr.ext' (H.neg _) (H.neg _)⟩
    · refine (H.add _ _).trans ?_
      refine congr (congrArg _ (H.mul _ _)) ((H.mul _ _).trans (congrArg _ (H.mul _ _)))
    · refine (H.add _ _).trans ?_
      refine congr (congrArg _ ((H.add _ _).trans (congr (congrArg _ (H.mul _ _)) (H.mul _ _)))) (H.mul _ _)
  z u := dvdB p u.x && dvdB p u.y
  zt h := Pr.ext' ((redZ hp).zt (andT h).1) ((redZ hp).zt (andT h).2)
  zf {u} h e := by
    cases h1 : dvdB p u.x with
    | false => exact (redZ hp).zf h1 (congrArg Pr.x e)
    | true =>
      rw [h1] at h
      exact (redZ hp).zf (a := u.y) h (congrArg Pr.y e)

end

def redT : Red (TCR intCR 1 1).op F8 where
  f u := ⟨pi' (ppos p2) u.x, pi' (ppos p2) u.y, pi' (ppos p2) u.z⟩
  hom := by
    have H := (redZ p2).hom
    have A : ∀ {a b : Int} {c d : Fin 2}, pi' (ppos p2) a = c → pi' (ppos p2) b = d → pi' (ppos p2) (a + b) = zadd' (ppos p2) c d :=
      fun h h' => by rw [← h, ← h']; exact H.add _ _
    have M : ∀ {a b : Int} {c d : Fin 2}, pi' (ppos p2) a = c → pi' (ppos p2) b = d → pi' (ppos p2) (a * b) = zmul' (ppos p2) c d :=
      fun h h' => by rw [← h, ← h']; exact H.mul _ _
    refine ⟨fun u v => Tr.ext' (H.add _ _) (H.add _ _) (H.add _ _), fun u v => Tr.ext' ?_ ?_ ?_,
      fun u => Tr.ext' (H.neg _) (H.neg _) (H.neg _)⟩
    · exact A (M rfl rfl) (M rfl (A (M rfl rfl) (M rfl rfl)))
    · exact A (A (M rfl rfl) (M rfl rfl)) (A (M rfl (A (M rfl rfl) (M rfl rfl))) (M rfl (M rfl rfl)))
    · exact A (A (A (M rfl rfl) (M rfl rfl)) (M rfl rfl)) (M rfl (M rfl rfl))
  z u := dvdB 2 u.x && (dvdB 2 u.y && dvdB 2 u.z)
  zt h := Tr.ext' ((redZ p2).zt (andT h).1) ((redZ p2).zt (andT (andT h).2).1) ((redZ p2).zt (andT (andT h).2).2)
  zf {u} h e := by
    cases h1 : dvdB 2 u.x with
    | false => exact (redZ p2).zf h1 (congrArg Tr.x e)
    | true =>
      rw [h1] at h
      cases h2 : dvdB 2 u.y with
      | false => exact (redZ p2).zf h2 (congrArg Tr.y e)
      | true =>
        rw [h2] at h
        exact (redZ p2).zf (a := u.z) h (congrArg Tr.z e)

end SignP
