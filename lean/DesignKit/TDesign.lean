import DesignKit.Tools
set_option genInjectivity false
set_option genCtorIdx false
namespace DesignKit

noncomputable def incl (v : Nat) (X Y : Nat → Bool) : Bool := allB v (fun p => !(X p) || Y p)

theorem incl_iff {v : Nat} {X Y : Nat → Bool} :
    incl v X Y = true ↔ ∀ p, p < v → X p = true → Y p = true := by
  constructor
  · intro h p hp hx
    have h1 : (!(X p) || Y p) = true := allB_spec h p hp
    rw [hx] at h1; exact h1
  · intro h
    apply allB_true
    intro p hp
    cases hx : X p with
    | false => rfl
    | true => exact h p hp hx

theorem incl_congr {v : Nat} {X X' Y Y' : Nat → Bool} (hX : ∀ p, p < v → X p = X' p)
    (hY : ∀ p, p < v → Y p = Y' p) : incl v X Y = incl v X' Y' := by
  apply bool_eq_of_iff
  constructor
  · intro h
    have h := incl_iff.1 h
    exact incl_iff.2 (fun p hp hx => by rw [← hY p hp]; exact h p hp (by rw [hX p hp]; exact hx))
  · intro h
    have h := incl_iff.1 h
    exact incl_iff.2 (fun p hp hx => by rw [hY p hp]; exact h p hp (by rw [← hX p hp]; exact hx))

theorem incl_empty {v : Nat} {X : Nat → Bool} (h : cnt v X = 0) (Y : Nat → Bool) :
    incl v X Y = true := by
  apply incl_iff.2
  intro p hp hx
  rw [all_false_of_cnt_zero h p hp] at hx; exact nomatch hx

noncomputable def ins (x : Nat) (X : Nat → Bool) : Nat → Bool := fun p => Nat.beq p x || X p

noncomputable def del (x : Nat) (X : Nat → Bool) : Nat → Bool := fun p => X p && !(Nat.beq p x)

theorem ins_self (x : Nat) (X : Nat → Bool) : ins x X x = true := bor_left _ (nbeq_refl x)
theorem ins_ne {x p : Nat} (h : p ≠ x) (X : Nat → Bool) : ins x X p = X p := by
  show (Nat.beq p x || X p) = X p
  cases hb : Nat.beq p x with
  | true => exact absurd (nbeq_eq hb) h
  | false => rfl
theorem del_self (x : Nat) (X : Nat → Bool) : del x X x = false := by
  show (X x && !(Nat.beq x x)) = false
  rw [nbeq_refl]; cases X x <;> rfl
theorem del_ne {x p : Nat} (h : p ≠ x) (X : Nat → Bool) : del x X p = X p := by
  show (X p && !(Nat.beq p x)) = X p
  cases hb : Nat.beq p x with
  | true => exact absurd (nbeq_eq hb) h
  | false => cases X p <;> rfl

theorem cnt_del {v x : Nat} {X : Nat → Bool} (hx : x < v) (h : X x = true) :
    cnt v X = cnt v (del x X) + 1 := cnt_erase_eq hx h

theorem cnt_ins {v x : Nat} {X : Nat → Bool} (hx : x < v) (h : X x = false) :
    cnt v (ins x X) = cnt v X + 1 := by
  rw [cnt_del hx (ins_self x X)]
  rw [cnt_congr (fun p _ => ?_)]
  by_cases e : p = x
  · rw [e, del_self, h]
  · rw [del_ne e, ins_ne e]

theorem incl_ins {v x : Nat} (hx : x < v) (X Y : Nat → Bool) :
    incl v (ins x X) Y = (Y x && incl v X Y) := by
  apply bool_eq_of_iff
  constructor
  · intro h
    have h := incl_iff.1 h
    refine band_intro (h x hx (ins_self x X)) (incl_iff.2 (fun p hp hX => ?_))
    exact h p hp (bor_right _ hX)
  · intro h
    have h2 := incl_iff.1 (band_right h)
    apply incl_iff.2
    intro p hp hX
    cases bor_cases hX with
    | inl e => rw [nbeq_eq e]; exact band_left h
    | inr e => exact h2 p hp e

theorem peel {v u : Nat} {X : Nat → Bool} (h : cnt v X = u+1) :
    ∃ x, x < v ∧ X x = true ∧ cnt v (del x X) = u ∧
      ∀ Y, incl v X Y = (Y x && incl v (del x X) Y) := by
  obtain ⟨x, hx, hX⟩ := exists_of_cnt_pos (n := v) (f := X) (by rw [h]; exact Nat.succ_pos u)
  refine ⟨x, hx, hX, ?_, fun Y => ?_⟩
  · have := cnt_del hx hX
    rw [h] at this; exact (Nat.succ.inj this).symm
  · rw [← incl_ins hx]
    apply incl_congr _ (fun _ _ => rfl)
    intro p _
    by_cases e : p = x
    · rw [e, ins_self, hX]
    · rw [ins_ne e, del_ne e]

noncomputable def firstN (m : Nat) : Nat → Bool := fun p => Nat.ble (p+1) m

theorem cnt_firstN {v m : Nat} (h : m ≤ v) : cnt v (firstN m) = m := by
  obtain ⟨d, hd⟩ := Nat.le.dest h
  have h1 : cnt m (firstN m) = m := cnt_all (fun p hp => Nat.ble_eq_true_of_le hp)
  rw [← hd, cnt_split, h1, cnt_eq_zero (fun p _ => ?_), Nat.add_zero]
  show Nat.ble (m+p+1) m = false
  cases hb : Nat.ble (m+p+1) m with
  | false => rfl
  | true =>
    exact absurd (Nat.le_of_ble_eq_true hb) (Nat.not_le_of_gt (Nat.lt_succ_of_le (Nat.le_add_right m p)))

theorem exists_subset {v m : Nat} (Y : Nat → Bool) (h : m ≤ cnt v Y) :
    ∃ X, cnt v X = m ∧ ∀ p, X p = true → Y p = true := by
  obtain ⟨d, hd⟩ := Nat.le.dest h
  induction d generalizing Y with
  | zero => exact ⟨Y, hd.symm, fun _ e => e⟩
  | succ d ih =>
    obtain ⟨x, _, _, hc, _⟩ := peel (u := m+d) hd.symm
    obtain ⟨X, hX, hsub⟩ := ih (del x Y) (by rw [hc]; exact Nat.le_add_right m d) hc.symm
    exact ⟨X, hX, fun p e => band_left (hsub p e)⟩

theorem cnt_and_add {v : Nat} (X Y : Nat → Bool) :
    cnt v (fun p => !(X p) && Y p) + cnt v (fun p => X p && Y p) = cnt v Y := by
  apply zcast_inj
  rw [Int.natCast_add, cnt_S, cnt_S, cnt_S, ← S_add]
  apply S_congr
  intro p _
  cases X p <;> cases Y p <;> rfl

theorem cnt_or_and {v : Nat} (X Y : Nat → Bool) :
    cnt v (fun p => X p || Y p) + cnt v (fun p => X p && Y p) = cnt v X + cnt v Y := by
  apply zcast_inj
  rw [Int.natCast_add, Int.natCast_add, cnt_S, cnt_S, cnt_S, cnt_S, ← S_add, ← S_add]
  apply S_congr
  intro p _
  cases X p <;> cases Y p <;> rfl

theorem incl_or {v : Nat} (X Y Z : Nat → Bool) :
    incl v (fun p => X p || Y p) Z = (incl v X Z && incl v Y Z) := by
  apply bool_eq_of_iff
  constructor
  · intro h
    have h := incl_iff.1 h
    exact band_intro (incl_iff.2 (fun p hp e => h p hp (bor_left _ e)))
      (incl_iff.2 (fun p hp e => h p hp (bor_right _ e)))
  · intro h
    have h1 := incl_iff.1 (band_left h)
    have h2 := incl_iff.1 (band_right h)
    apply incl_iff.2
    intro p hp e
    cases bor_cases e with
    | inl e => exact h1 p hp e
    | inr e => exact h2 p hp e

theorem incl_and {v : Nat} (X Y Z : Nat → Bool) :
    incl v X (fun p => Y p && Z p) = (incl v X Y && incl v X Z) := by
  apply bool_eq_of_iff
  constructor
  · intro h
    have h := incl_iff.1 h
    exact band_intro (incl_iff.2 (fun p hp e => band_left (h p hp e)))
      (incl_iff.2 (fun p hp e => band_right (h p hp e)))
  · intro h
    have h1 := incl_iff.1 (band_left h)
    have h2 := incl_iff.1 (band_right h)
    apply incl_iff.2
    exact fun p hp e => band_intro (h1 p hp e) (h2 p hp e)

noncomputable def cover (A : Nat → Nat → Bool) (v b : Nat) (X : Nat → Bool) : Nat :=
  cnt b (fun j => incl v X (fun p => A p j))

structure IsTDesign (A : Nat → Nat → Bool) (v b t k lam : Nat) : Prop where
  size_eq : ∀ j, j < b → size A v j = k
  cover_eq : ∀ X : Nat → Bool, cnt v X = t → cover A v b X = lam

theorem cover_congr {A : Nat → Nat → Bool} {v b : Nat} {X Y : Nat → Bool}
    (h : ∀ p, p < v → X p = Y p) : cover A v b X = cover A v b Y :=
  cnt_congr (fun _ _ => incl_congr h (fun _ _ => rfl))

theorem cover_empty {A : Nat → Nat → Bool} {v b : Nat} {X : Nat → Bool} (h : cnt v X = 0) :
    cover A v b X = b := cnt_all (fun _ _ => incl_empty h _)

theorem cover_ins {A : Nat → Nat → Bool} {v b x : Nat} (hx : x < v) (X : Nat → Bool) :
    cover A v b (ins x X) = cnt b (fun j => A x j && incl v X (fun p => A p j)) :=
  cnt_congr (fun _ _ => incl_ins hx X _)

theorem cover_step {A : Nat → Nat → Bool} {v b k u : Nat} (hs : ∀ j, j < b → size A v j = k)
    {X : Nat → Bool} (hX : cnt v X = u) :
    S v (fun p => ind (!(X p)) * (cover A v b (ins p X) : Int))
      = ((k:Int) - u) * (cover A v b X : Int) := by
  have e1 : S v (fun p => ind (!(X p)) * (cover A v b (ins p X) : Int))
      = S v (fun p => S b (fun j => ind (incl v X (fun p => A p j))
          * (ind (!(X p)) * ind (A p j)))) := by
    apply S_congr
    intro p hp
    rw [cover_ins hp, cnt_S, ← S_mul]
    exact S_congr (fun j _ => by
      rw [ind_and]
      exact ring3 (ind (!(X p))) (ind (A p j)) (ind (incl v X (fun p => A p j)))
        (fun a b c => a * (b * c)) (fun a b c => c * (a * b)) rfl)
  rw [e1, S_swap, cover, cnt_S, ← S_mul]
  apply S_congr
  intro j hj
  rw [S_mul]
  cases hi : incl v X (fun p => A p j) with
  | false =>
    show 0 * _ = _ * 0
    rw [zzero_mul, zmul_zero]
  | true =>
    show 1 * S v (fun p => ind (!(X p)) * ind (A p j)) = ((k:Int) - u) * 1
    rw [Int.one_mul, zmul_one]
    have h1 := cnt_and_add (v := v) X (fun p => A p j)
    have h2 : cnt v (fun p => X p && A p j) = u := by
      rw [← hX]
      apply cnt_congr
      intro p hp
      cases hx : X p with
      | false => rfl
      | true => exact incl_iff.1 hi p hp hx
    have h3 : cnt v (fun p => A p j) = k := hs j hj
    rw [h2, h3] at h1
    have h4 : (cnt v (fun p => !(X p) && A p j) : Int) = S v (fun p => ind (!(X p)) * ind (A p j)) := by
      rw [cnt_S]; exact S_congr (fun p _ => ind_and _ _)
    rw [← h4, ← h1]
    exact ring2 (cnt v (fun p => !(X p) && A p j) : Int) (u:Int) (fun a u => a) (fun a u => a + u - u)
      rfl

noncomputable def lamT (A : Nat → Nat → Bool) (v b u : Nat) : Nat := cover A v b (firstN u)

theorem cover_const {A : Nat → Nat → Bool} {v b t k lam : Nat} (h : IsTDesign A v b t k lam)
    (hk : t ≤ k) : ∀ (d u : Nat), u + d = t → ∀ X Y : Nat → Bool, cnt v X = u → cnt v Y = u →
      cover A v b X = cover A v b Y
  | 0, u, e, X, Y, hX, hY => by
    rw [Nat.add_zero] at e
    rw [h.cover_eq X (hX.trans e), h.cover_eq Y (hY.trans e)]
  | d+1, u, e, X, Y, hX, hY => by
    have key : ∀ X : Nat → Bool, cnt v X = u → ((k:Int) - u) * (cover A v b X : Int)
        = ((v:Int) - u) * (lamT A v b (u+1) : Int) := by
      intro X hX
      rw [← cover_step h.size_eq hX]
      have e1 : S v (fun p => ind (!(X p)) * (cover A v b (ins p X) : Int))
          = S v (fun p => ind (!(X p)) * (lamT A v b (u+1) : Int)) := by
        apply S_congr
        intro p hp
        cases hx : X p with
        | true =>
          show 0 * _ = 0 * _
          rw [zzero_mul, zzero_mul]
        | false =>
          have hc : cnt v (ins p X) = u+1 := by rw [cnt_ins hp hx, hX]
          have hv : u+1 ≤ v := by rw [← hc]; exact cnt_le _ _
          rw [cover_const h hk d (u+1) (by rw [← e]; exact Nat.succ_add u d) (ins p X) (firstN (u+1))
            hc (cnt_firstN hv)]
          rfl
      have e2 : S v (fun p => ind (!(X p))) = (v:Int) - u := by
        have := zcast_eq (cnt_not v X)
        rw [Int.natCast_add, cnt_S, hX] at this
        exact lc1 this 1 (ring3 (S v (fun p => ind (!(X p)))) (u:Int) (v:Int) (fun a u v => a - (v - u))
          (fun a u v => 1 * (a + u - v)) rfl)
      rw [e1, S_mul_right, e2]
    have hu : u < k := by
      apply Nat.lt_of_lt_of_le _ hk
      rw [← e]; exact Nat.lt_succ_of_le (Nat.le_add_right u d)
    apply zcast_inj
    apply zmul_left_cancel (a := (k:Int) - u) _ ((key X hX).trans (key Y hY).symm)
    rw [← zcast_sub (Nat.le_of_lt hu)]
    exact zcast_ne_zero (Nat.pos_of_ne_zero (fun e0 => by
      have h1 := nsub_add_cancel (Nat.le_of_lt hu)
      rw [e0, Nat.zero_add] at h1
      exact absurd h1 (Nat.ne_of_lt hu)))

theorem cover_eq_lamT {A : Nat → Nat → Bool} {v b t k lam : Nat} (h : IsTDesign A v b t k lam)
    (hk : t ≤ k) {u : Nat} (hu : u ≤ t) {X : Nat → Bool} (hX : cnt v X = u) :
    cover A v b X = lamT A v b u := by
  obtain ⟨d, hd⟩ := Nat.le.dest hu
  have huv : u ≤ v := by rw [← hX]; exact cnt_le _ _
  exact cover_const h hk d u hd X (firstN u) hX (cnt_firstN huv)

theorem IsTDesign.lower {A : Nat → Nat → Bool} {v b t k lam u : Nat} (h : IsTDesign A v b t k lam)
    (hk : t ≤ k) (hu : u ≤ t) : IsTDesign A v b u k (lamT A v b u) where
  size_eq := h.size_eq
  cover_eq := fun _ hX => cover_eq_lamT h hk hu hX

theorem lamT_zero (A : Nat → Nat → Bool) (v b : Nat) : lamT A v b 0 = b :=
  cover_empty (cnt_firstN (Nat.zero_le v))

theorem lamT_top {A : Nat → Nat → Bool} {v b t k lam : Nat} (h : IsTDesign A v b t k lam)
    (hv : t ≤ v) : lamT A v b t = lam := h.cover_eq _ (cnt_firstN hv)

theorem lamT_step {A : Nat → Nat → Bool} {v b t k lam u : Nat} (h : IsTDesign A v b t k lam)
    (hk : t ≤ k) (hu : u < t) (huv : u ≤ v) :
    ((k:Int) - u) * (lamT A v b u : Int) = ((v:Int) - u) * (lamT A v b (u+1) : Int) := by
  have hX := cnt_firstN huv
  show ((k:Int) - u) * (cover A v b (firstN u) : Int) = _
  rw [← cover_step h.size_eq hX]
  have e1 : S v (fun p => ind (!(firstN u p)) * (cover A v b (ins p (firstN u)) : Int))
      = S v (fun p => ind (!(firstN u p)) * (lamT A v b (u+1) : Int)) := by
    apply S_congr
    intro p hp
    cases hx : firstN u p with
    | true =>
      show 0 * _ = 0 * _
      rw [zzero_mul, zzero_mul]
    | false => rw [cover_eq_lamT h hk hu (by rw [cnt_ins hp hx, hX])]
  have e2 : S v (fun p => ind (!(firstN u p))) = (v:Int) - u := by
    have := zcast_eq (cnt_not v (firstN u))
    rw [Int.natCast_add, cnt_S, hX] at this
    exact lc1 this 1 (ring3 (S v (fun p => ind (!(firstN u p)))) (u:Int) (v:Int)
      (fun a u v => a - (v - u)) (fun a u v => 1 * (a + u - v)) rfl)
  rw [e1, S_mul_right, e2]

noncomputable def missing (A : Nat → Nat → Bool) (v b : Nat) (X Y : Nat → Bool) : Nat :=
  cnt b (fun j => incl v X (fun p => A p j) && incl v Y (fun p => !(A p j)))

noncomputable def bet (A : Nat → Nat → Bool) (v b : Nat) : Nat → Nat → Int
  | 0, p => (lamT A v b p : Int)
  | q+1, p => bet A v b q p - bet A v b q (p+1)

theorem missing_eq {A : Nat → Nat → Bool} {v b t k lam : Nat} (h : IsTDesign A v b t k lam)
    (hk : t ≤ k) : ∀ (q p : Nat) (X Y : Nat → Bool), p + q ≤ t → cnt v X = p → cnt v Y = q →
      (∀ x, x < v → X x = true → Y x = false) → (missing A v b X Y : Int) = bet A v b q p
  | 0, p, X, Y, hpq, hX, hY, _ => by
    show (missing A v b X Y : Int) = (lamT A v b p : Int)
    have hpt : p ≤ t := hpq
    rw [← cover_eq_lamT h hk hpt hX]
    exact zcast_eq (cnt_congr (fun j _ => by
      rw [incl_empty hY]; cases incl v X (fun p => A p j) <;> rfl))
  | q+1, p, X, Y, hpq, hX, hY, hd => by
    obtain ⟨y, hy, hYy, hY', hincl⟩ := peel hY
    have hXy : X y = false := by
      cases hx : X y with
      | false => rfl
      | true => rw [hd y hy hx] at hYy; exact nomatch hYy
    have i1 := missing_eq h hk q p X (del y Y) (Nat.le_of_succ_le hpq) hX hY' (fun x hx hXx => by
      show (Y x && !(Nat.beq x y)) = false
      rw [hd x hx hXx]; rfl)
    have i2 := missing_eq h hk q (p+1) (ins y X) (del y Y)
      (by rw [Nat.succ_add]; exact hpq) (by rw [cnt_ins hy hXy, hX]) hY' (fun x hx hXx => by
        by_cases e : x = y
        · rw [e]; exact del_self y Y
        · rw [ins_ne e] at hXx
          show (Y x && !(Nat.beq x y)) = false
          rw [hd x hx hXx]; rfl)
    show (missing A v b X Y : Int) = bet A v b q p - bet A v b q (p+1)
    rw [← i1, ← i2]
    show (missing A v b X Y : Int)
      = (cnt b (fun j => incl v X (fun p => A p j) && incl v (del y Y) (fun p => !(A p j))) : Int)
        - (cnt b (fun j => incl v (ins y X) (fun p => A p j) && incl v (del y Y) (fun p => !(A p j))) : Int)
    rw [missing, cnt_S, cnt_S, cnt_S, ← S_sub]
    apply S_congr
    intro j _
    rw [hincl, incl_ins hy]
    cases A y j <;> cases incl v X (fun p => A p j) <;> cases incl v (del y Y) (fun p => !(A p j)) <;>
      rfl

theorem bet_pos {A : Nat → Nat → Bool} {v b t k lam : Nat} (h : IsTDesign A v b t k lam)
    (hk : t ≤ k) (hb : 0 < b) {p q : Nat} (hp : p ≤ k) (hq : k + q ≤ v) (hpq : p + q ≤ t) :
    ∃ m : Nat, bet A v b q p = m ∧ 0 < m := by
  have h1 : cnt v (fun x => A x 0) = k := h.size_eq 0 hb
  obtain ⟨X, hX, hXs⟩ := exists_subset (v := v) (m := p) (fun x => A x 0) (by rw [h1]; exact hp)
  have h2 : q ≤ cnt v (fun x => !(A x 0)) := by
    have := cnt_not v (fun x => A x 0)
    rw [h1] at this
    rw [← this, Nat.add_comm k q] at hq
    exact Nat.le_of_not_lt (fun hlt => Nat.not_lt_of_le hq (Nat.add_lt_add_right hlt k))
  obtain ⟨Y, hY, hYs⟩ := exists_subset (v := v) (m := q) (fun x => !(A x 0)) h2
  have hd : ∀ x, x < v → X x = true → Y x = false := by
    intro x _ hx
    cases hy : Y x with
    | false => rfl
    | true =>
      have a1 : A x 0 = true := hXs x hx
      have a2 : (!(A x 0)) = true := hYs x hy
      rw [a1] at a2; exact nomatch a2
  refine ⟨missing A v b X Y, (missing_eq h hk q p X Y hpq hX hY hd).symm, ?_⟩
  exact cnt_pos hb (band_intro (incl_iff.2 (fun x _ hx => hXs x hx))
    (incl_iff.2 (fun x _ hy => hYs x hy)))

noncomputable def noneB : Nat → Bool := fun _ => false
theorem cnt_noneB (v : Nat) : cnt v noneB = 0 := cnt_eq_zero (fun _ _ => rfl)

theorem tdesign_two_iff {A : Nat → Nat → Bool} {v b k lam : Nat} :
    IsTDesign A v b 2 k lam ↔ Is2Design A v b k lam := by
  constructor
  · intro h
    refine ⟨h.size_eq, fun p q hp hq hpq => ?_⟩
    have hq1 : cnt v (ins q noneB) = 1 := by rw [cnt_ins hq rfl, cnt_noneB]
    have hc : cnt v (ins p (ins q noneB)) = 2 := by
      rw [cnt_ins hp (ins_ne hpq noneB), hq1]
    rw [← h.cover_eq _ hc, cover_ins hp]
    apply cnt_congr
    intro j _
    rw [incl_ins hq, incl_empty (cnt_noneB v)]
    cases A p j <;> cases A q j <;> rfl
  · intro h
    refine ⟨h.size_eq, fun X hX => ?_⟩
    obtain ⟨p, hp, _, hc1, e1⟩ := peel hX
    obtain ⟨q, hq, hXq, hc0, e0⟩ := peel hc1
    have hpq : p ≠ q := by
      intro e; rw [← e, del_self] at hXq; exact nomatch hXq
    rw [← h.joint_eq p q hp hq hpq]
    apply cnt_congr
    intro j _
    rw [e1, e0, incl_empty hc0]
    cases A p j <;> cases A q j <;> rfl

noncomputable def joint3 (A : Nat → Nat → Bool) (b p q r : Nat) : Nat :=
  cnt b (fun j => A p j && A q j && A r j)

theorem tdesign_three_iff {A : Nat → Nat → Bool} {v b k lam : Nat} :
    IsTDesign A v b 3 k lam ↔ (∀ j, j < b → size A v j = k) ∧
      ∀ p q r, p < v → q < v → r < v → p ≠ q → p ≠ r → q ≠ r → joint3 A b p q r = lam := by
  constructor
  · intro h
    refine ⟨h.size_eq, fun p q r hp hq hr hpq hpr hqr => ?_⟩
    have hr1 : cnt v (ins r noneB) = 1 := by rw [cnt_ins hr rfl, cnt_noneB]
    have hq1 : cnt v (ins q (ins r noneB)) = 2 := by
      rw [cnt_ins hq (ins_ne hqr noneB), hr1]
    have hc : cnt v (ins p (ins q (ins r noneB))) = 3 := by
      rw [cnt_ins hp ((ins_ne hpq _).trans (ins_ne hpr noneB)), hq1]
    rw [← h.cover_eq _ hc, cover_ins hp]
    apply cnt_congr
    intro j _
    rw [incl_ins hq, incl_ins hr, incl_empty (cnt_noneB v)]
    cases A p j <;> cases A q j <;> cases A r j <;> rfl
  · intro h
    refine ⟨h.1, fun X hX => ?_⟩
    obtain ⟨p, hp, _, hc2, e2⟩ := peel hX
    obtain ⟨q, hq, hXq, hc1, e1⟩ := peel hc2
    obtain ⟨r, hr, hXr, hc0, e0⟩ := peel hc1
    have hpq : p ≠ q := by
      intro e; rw [← e, del_self] at hXq; exact nomatch hXq
    have hqr : q ≠ r := by
      intro e; rw [← e, del_self] at hXr; exact nomatch hXr
    have hpr : p ≠ r := by
      intro e
      rw [← e] at hXr
      have : del p X p = true := band_left hXr
      rw [del_self] at this; exact nomatch this
    rw [← h.2 p q r hp hq hr hpq hpr hqr]
    apply cnt_congr
    intro j _
    rw [e2, e1, e0, incl_empty hc0]
    cases A p j <;> cases A q j <;> cases A r j <;> rfl

end DesignKit
