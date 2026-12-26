import DesignKit.TDesign
set_option genInjectivity false
set_option genCtorIdx false
namespace DesignKit

noncomputable def C : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, m+1 => C n (m+1) + C n m

theorem C_zero : ∀ n, C n 0 = 1
  | 0 => rfl
  | _+1 => rfl

theorem C_gt : ∀ n m, n < m → C n m = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _+1, _ => rfl
  | n+1, 0, h => absurd h (Nat.not_lt_zero _)
  | n+1, m+1, h => by
    show C n (m+1) + C n m = 0
    rw [C_gt n (m+1) (Nat.lt_of_succ_lt h), C_gt n m (Nat.lt_of_succ_lt_succ h)]

theorem C_self : ∀ n, C n n = 1
  | 0 => rfl
  | n+1 => by
    show C n (n+1) + C n n = 1
    rw [C_gt n (n+1) (Nat.lt_succ_self n), C_self n]

theorem C_one : ∀ n, C n 1 = n
  | 0 => rfl
  | n+1 => by
    show C n 1 + C n 0 = n+1
    rw [C_one n, C_zero n]

theorem C_fact : ∀ m d, C (m+d) m * (fact m * fact d) = fact (m+d) := by
  intro m
  induction m with
  | zero =>
    intro d
    rw [Nat.zero_add, C_zero, Nat.one_mul]
    exact Nat.one_mul _
  | succ m ihm =>
    intro d
    induction d with
    | zero =>
      rw [Nat.add_zero, C_self, Nat.one_mul]
      exact Nat.mul_one _
    | succ d ihd =>
      have h1 := ihm (d+1)
      have e1 : m + (d+1) = m + 1 + d := by rw [Nat.succ_add]; rfl
      rw [e1] at h1
      show (C (m+1+d) (m+1) + C (m+1+d) m) * (fact m * (m+1) * (fact d * (d+1)))
        = fact (m+1+d) * (m+1+d+1)
      have h1' : C (m+1+d) m * (fact m * (fact d * (d+1))) = fact (m+1+d) := h1
      have h2' : C (m+1+d) (m+1) * (fact m * (m+1) * fact d) = fact (m+1+d) := ihd
      have z1 : (C (m+1+d) m : Int) * (fact m * (fact d * ((d:Int)+1))) = fact (m+1+d) := zcast_eq h1'
      have z2 : (C (m+1+d) (m+1) : Int) * (fact m * ((m:Int)+1) * fact d) = fact (m+1+d) := zcast_eq h2'
      apply zcast_inj
      show ((C (m+1+d) (m+1) : Int) + C (m+1+d) m) * (fact m * ((m:Int)+1) * (fact d * ((d:Int)+1)))
        = (fact (m+1+d) : Int) * ((m:Int)+1+d+1)
      exact lc2 z2 z1 ((d:Int)+1) ((m:Int)+1) (ring8 (C (m+1+d) (m+1) : Int) (C (m+1+d) m : Int)
        (fact m : Int) (fact d : Int) (m:Int) (d:Int) (fact (m+1+d) : Int) 0
        (fun a c p q m d f _ => (a + c) * (p * (m+1) * (q * (d+1))) - f * (m+1+d+1))
        (fun a c p q m d f _ => (d+1) * (a * (p * (m+1) * q) - f)
          + (m+1) * (c * (p * (q * (d+1))) - f)) rfl)

noncomputable def ksub : Nat → Nat → Nat → Nat → Bool
  | 0, 0, _ => noneB
  | 0, _+1, _ => noneB
  | _+1, 0, _ => noneB
  | n+1, m+1, i => if i < C n (m+1) then ksub n (m+1) i else ins n (ksub n m (i - C n (m+1)))

theorem ksub_lt {n m i : Nat} (h : i < C n (m+1)) : ksub (n+1) (m+1) i = ksub n (m+1) i :=
  ite_eq_left h
theorem ksub_ge (n m i : Nat) : ksub (n+1) (m+1) (C n (m+1) + i) = ins n (ksub n m i) := by
  show (if C n (m+1) + i < C n (m+1) then ksub n (m+1) (C n (m+1) + i)
    else ins n (ksub n m (C n (m+1) + i - C n (m+1)))) = _
  rw [ite_eq_right (Nat.not_lt_of_le (Nat.le_add_right _ _)), nadd_sub_cancel_left]

theorem ksub_cases {n m i : Nat} (h : i < C (n+1) (m+1)) :
    i < C n (m+1) ∨ ∃ i', i' < C n m ∧ i = C n (m+1) + i' := by
  cases Nat.lt_or_ge i (C n (m+1)) with
  | inl h' => exact Or.inl h'
  | inr h' =>
    obtain ⟨i', hi'⟩ := Nat.le.dest h'
    refine Or.inr ⟨i', ?_, hi'.symm⟩
    rw [← hi'] at h
    exact Nat.lt_of_add_lt_add_left h

theorem S_ksub (n m : Nat) (f : (Nat → Bool) → Int) :
    S (C (n+1) (m+1)) (fun i => f (ksub (n+1) (m+1) i))
      = S (C n (m+1)) (fun i => f (ksub n (m+1) i)) + S (C n m) (fun i => f (ins n (ksub n m i))) := by
  show S (C n (m+1) + C n m) (fun i => f (ksub (n+1) (m+1) i)) = _
  rw [S_split, S_congr (fun i hi => congrArg f (ksub_lt hi)),
    S_congr (fun i _ => congrArg f (ksub_ge n m i))]

theorem ksub_support : ∀ n m i p, n ≤ p → ksub n m i p = false
  | 0, 0, _, _, _ => rfl
  | 0, _+1, _, _, _ => rfl
  | _+1, 0, _, _, _ => rfl
  | n+1, m+1, i, p, h => by
    by_cases hi : i < C n (m+1)
    · rw [ksub_lt hi]; exact ksub_support n (m+1) i p (Nat.le_of_succ_le h)
    · obtain ⟨i', hi'⟩ := Nat.le.dest (Nat.le_of_not_lt hi)
      rw [← hi', ksub_ge, ins_ne (Nat.ne_of_gt h)]
      exact ksub_support n m i' p (Nat.le_of_succ_le h)

theorem ksub_card : ∀ n m i, i < C n m → cnt n (ksub n m i) = m
  | 0, 0, _, _ => rfl
  | 0, _+1, _, h => absurd h (Nat.not_lt_zero _)
  | n+1, 0, _, _ => cnt_noneB (n+1)
  | n+1, m+1, i, h => by
    cases ksub_cases h with
    | inl hi =>
      rw [ksub_lt hi]
      show cnt n (ksub n (m+1) i) + (ksub n (m+1) i n).toNat = m+1
      rw [ksub_support n (m+1) i n (Nat.le_refl n), ksub_card n (m+1) i hi]; rfl
    | inr hi =>
      obtain ⟨i', hi', e⟩ := hi
      rw [e, ksub_ge]
      show cnt n (ins n (ksub n m i')) + (ins n (ksub n m i') n).toNat = m+1
      rw [ins_self, cnt_congr (fun p hp => ins_ne (Nat.ne_of_lt hp) _), ksub_card n m i' hi']; rfl

theorem sub_count : ∀ n m (X : Nat → Bool),
    S (C n m) (fun i => ind (incl n (ksub n m i) X)) = (C (cnt n X) m : Int)
  | 0, 0, _ => rfl
  | 0, _+1, _ => rfl
  | n+1, 0, X => by
    show 0 + ind (incl (n+1) noneB X) = (C (cnt (n+1) X) 0 : Int)
    rw [incl_empty (cnt_noneB (n+1)), C_zero]; rfl
  | n+1, m+1, X => by
    rw [S_ksub n m (fun Y => ind (incl (n+1) Y X))]
    have e1 : ∀ i, i < C n (m+1) → ind (incl (n+1) (ksub n (m+1) i) X)
        = ind (incl n (ksub n (m+1) i) X) := by
      intro i _
      show ind (incl n (ksub n (m+1) i) X && (!(ksub n (m+1) i n) || X n)) = _
      rw [ksub_support n (m+1) i n (Nat.le_refl n)]
      cases incl n (ksub n (m+1) i) X <;> rfl
    have e2 : ∀ i, i < C n m → ind (incl (n+1) (ins n (ksub n m i)) X)
        = ind (incl n (ksub n m i) X) * ind (X n) := by
      intro i _
      show ind (incl n (ins n (ksub n m i)) X && (!(ins n (ksub n m i) n) || X n)) = _
      rw [ins_self, incl_congr (fun p hp => ins_ne (Nat.ne_of_lt hp) _) (fun _ _ => rfl), ← ind_and]
      rfl
    rw [S_congr e1, S_congr e2, S_mul_right, sub_count n (m+1) X, sub_count n m X]
    show _ = (C (cnt n X + (X n).toNat) (m+1) : Int)
    cases X n with
    | false =>
      show _ + _ * 0 = (C (cnt n X) (m+1) : Int)
      rw [zmul_zero, zadd_zero]
    | true =>
      show _ + _ * 1 = ((C (cnt n X) (m+1) + C (cnt n X) m : Nat) : Int)
      rw [zmul_one]; rfl

theorem ksub_incl {v s l i : Nat} (hl : l < C v s) (hi : i < C v s) :
    ind (incl v (ksub v s l) (ksub v s i)) = dl l i := by
  have h1 : cnt (C v s) (fun l => incl v (ksub v s l) (ksub v s i)) = 1 := by
    apply zcast_inj
    rw [cnt_S, sub_count v s (ksub v s i), ksub_card v s i hi, C_self]
  obtain ⟨l0, _, _, huniq⟩ := cnt_eq_one_iff.1 h1
  have hii : incl v (ksub v s i) (ksub v s i) = true := incl_iff.2 (fun _ _ h => h)
  by_cases e : l = i
  · rw [e, hii, dl_self]; rfl
  · rw [dl_ne e]
    cases hc : incl v (ksub v s l) (ksub v s i) with
    | false => rfl
    | true => exact absurd ((huniq l hl hc).trans (huniq i hi hii).symm) e

theorem tdesign_count {A : Nat → Nat → Bool} {v b t k lam : Nat} (h : IsTDesign A v b t k lam) :
    b * C k t = C v t * lam := by
  apply zcast_inj
  have e1 : S b (fun j => S (C v t) (fun i => ind (incl v (ksub v t i) (fun p => A p j))))
      = (b:Int) * (C k t : Int) := by
    rw [S_congr (fun j hj => by rw [sub_count v t (fun p => A p j)]), ← S_const]
    exact S_congr (fun j hj => by
      have : cnt v (fun p => A p j) = k := h.size_eq j hj
      rw [this])
  have e2 : S (C v t) (fun i => S b (fun j => ind (incl v (ksub v t i) (fun p => A p j))))
      = (C v t : Int) * (lam : Int) := by
    rw [← S_const]
    exact S_congr (fun i hi => by rw [← h.cover_eq _ (ksub_card v t i hi), cover, cnt_S])
  rw [Int.natCast_mul, Int.natCast_mul, ← e1, ← e2, S_swap]

theorem bet_expand (A : Nat → Nat → Bool) (v b : Nat) : ∀ (mu q p c L : Nat), p + mu = c → mu < L →
    bet A v b q p = S L (fun i => (C mu i : Int) * bet A v b (q+i) (c-i))
  | 0, q, p, c, 0, _, hL => absurd hL (Nat.lt_irrefl 0)
  | 0, q, p, c, L+1, hc, _ => by
    rw [S_head, S_eq_zero (fun i _ => ?_), zadd_zero]
    · show bet A v b q p = 1 * bet A v b (q+0) (c-0)
      rw [Int.one_mul]
      show bet A v b q p = bet A v b q c
      rw [← hc]; rfl
    · show 0 * _ = 0
      exact zzero_mul _
  | mu+1, q, p, c, 0, _, hL => absurd hL (Nat.not_lt_zero _)
  | mu+1, q, p, 0, L+1, hc, _ => absurd hc (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos mu)
      (Nat.le_add_left _ _)))
  | mu+1, q, p, c+1, L+1, hc, hL => by
    have h1 := bet_expand A v b mu q (p+1) (c+1) (L+1) (by rw [← hc]; exact Nat.succ_add p mu)
      (Nat.lt_of_succ_lt hL)
    have h2 := bet_expand A v b mu (q+1) p c L (Nat.succ.inj hc) (Nat.lt_of_succ_lt_succ hL)
    have h3 : bet A v b q p = bet A v b q (p+1) + bet A v b (q+1) p := by
      show _ = bet A v b q (p+1) + (bet A v b q p - bet A v b q (p+1))
      exact ring2 (bet A v b q p) (bet A v b q (p+1)) (fun a _ => a) (fun a b => b + (a - b)) rfl
    rw [h3, h1, h2, S_head, S_head, C_zero, zadd_assoc, ← S_add]
    have e0 : C (mu+1) 0 = 1 := rfl
    rw [e0]
    congr 1
    apply S_congr
    intro i _
    have e1 : c + 1 - (i+1) = c - i := Nat.succ_sub_succ c i
    have e2 : q + 1 + i = q + (i+1) := Nat.succ_add q i
    rw [e1, e2, ← zadd_mul]
    rfl

theorem rcw_rows {A : Nat → Nat → Bool} {v b s k lam : Nat} (h : IsTDesign A v b (2*s) k lam)
    (hk : 2*s ≤ k) (hv : k + s ≤ v) (hb : 0 < b) :
    RowsIndep (fun i j => ind (incl v (ksub v s i) (fun p => A p j))) (C v s) b := by
  intro x hx
  let a : Nat → Nat → Nat → Int := fun m l i => ind (incl v (ksub v m l) (ksub v s i))
  let G : Nat → Int := fun m => S (C v m) (fun l =>
    S (C v s) (fun i => x i * a m l i) * S (C v s) (fun i => x i * a m l i))

  have h0 : S (C v s) (fun i => S (C v s) (fun i' => x i * x i' * S b (fun j =>
      ind (incl v (ksub v s i) (fun p => A p j)) * ind (incl v (ksub v s i') (fun p => A p j))))) = 0 := by
    rw [← gram_sum b (C v s) x (fun j i => ind (incl v (ksub v s i) (fun p => A p j)))]
    exact S_eq_zero (fun j hj => by rw [hx j hj, zzero_mul])

  have h1 : ∀ i i', i < C v s → i' < C v s → S b (fun j =>
      ind (incl v (ksub v s i) (fun p => A p j)) * ind (incl v (ksub v s i') (fun p => A p j)))
      = S (s+1) (fun m => bet A v b m (2*s-m) * S (C v m) (fun l => a m l i * a m l i')) := by
    intro i i' hi hi'
    have hcard := cnt_or_and (v := v) (ksub v s i) (ksub v s i')
    rw [ksub_card v s i hi, ksub_card v s i' hi', ← Nat.two_mul] at hcard
    have hmu : cnt v (fun p => ksub v s i p && ksub v s i' p) < s+1 := by
      apply Nat.lt_succ_of_le
      have : cnt v (fun p => ksub v s i p && ksub v s i' p) ≤ cnt v (ksub v s i) :=
        cnt_mono (fun p _ e => band_left e)
      rw [ksub_card v s i hi] at this; exact this
    have e1 : S b (fun j =>
        ind (incl v (ksub v s i) (fun p => A p j)) * ind (incl v (ksub v s i') (fun p => A p j)))
        = (cover A v b (fun p => ksub v s i p || ksub v s i' p) : Int) := by
      rw [cover, cnt_S]
      exact S_congr (fun j _ => by rw [incl_or, ind_and])
    have hle : cnt v (fun p => ksub v s i p || ksub v s i' p) ≤ 2*s := by
      rw [← hcard]; exact Nat.le_add_right _ _
    rw [e1, cover_eq_lamT h hk hle rfl]
    have e2 := bet_expand A v b _ 0 _ (2*s) (s+1) hcard hmu
    refine Eq.trans e2 (S_congr (fun m _ => ?_))
    rw [← sub_count v m, Nat.zero_add, zmul_comm]
    congr 1
    exact S_congr (fun l _ => by
      show ind (incl v (ksub v m l) (fun p => ksub v s i p && ksub v s i' p)) = _
      rw [incl_and, ind_and])

  have h2 : S (s+1) (fun m => bet A v b m (2*s-m) * G m) = 0 := by
    rw [← h0]
    have e : ∀ m, m < s+1 → bet A v b m (2*s-m) * G m
        = S (C v s) (fun i => S (C v s) (fun i' => bet A v b m (2*s-m) * (x i * x i'
            * S (C v m) (fun l => a m l i * a m l i')))) := by
      intro m _
      show bet A v b m (2*s-m) * S (C v m) _ = _
      rw [gram_sum (C v m) (C v s) x (a m), ← S_mul]
      exact S_congr (fun i _ => (S_mul _ _ _).symm)
    rw [S_congr e, S_swap]
    apply S_congr
    intro i hi
    rw [S_swap]
    apply S_congr
    intro i' hi'
    rw [h1 i i' hi hi', ← S_mul]
    exact S_congr (fun m _ => zmul_left_comm _ _ _)

  have hG : ∀ m, ∃ g : Nat, G m = g := fun m => S_nonneg (fun l _ => by
    obtain ⟨g, hg, _⟩ := zsq_nat (S (C v s) (fun i => x i * a m l i))
    exact ⟨g, hg⟩)
  have hB : ∀ m, m < s+1 → ∃ g : Nat, bet A v b m (2*s-m) = g ∧ 0 < g := by
    intro m hm
    have hms : m ≤ s := Nat.le_of_lt_succ hm
    have hm2 : m ≤ 2*s := by rw [Nat.two_mul]; exact Nat.le_trans hms (Nat.le_add_right s s)
    exact bet_pos h hk hb (Nat.le_trans (Nat.sub_le _ _) hk)
      (Nat.le_trans (Nat.add_le_add_left hms k) hv) (Nat.le_of_eq (nsub_add_cancel hm2))
  have h3 := S_nonneg_zero (fun m hm => by
    obtain ⟨g, hg, _⟩ := hB m hm
    obtain ⟨g', hg'⟩ := hG m
    exact ⟨g * g', by rw [hg, hg']; rfl⟩) h2 s (Nat.lt_succ_self s)
  obtain ⟨g, hg, hg0⟩ := hB s (Nat.lt_succ_self s)
  have h4 : G s = 0 := by
    rw [hg] at h3; exact zeq_zero_of_mul (zcast_ne_zero hg0) h3
  intro l hl
  have h5 := S_sq_zero h4 l hl
  rw [← h5, ← S_dl hl x]
  exact S_congr (fun i hi => by
    show dl l i * x i = x i * ind (incl v (ksub v s l) (ksub v s i))
    rw [ksub_incl hl hi, zmul_comm])

theorem ray_chaudhuri_wilson {A : Nat → Nat → Bool} {v b s k lam : Nat}
    (h : IsTDesign A v b (2*s) k lam) (hk : 2*s ≤ k) (hv : k + s ≤ v) (hb : 0 < b) : C v s ≤ b :=
  rank_le (rcw_rows h hk hv hb)

theorem blocks_pos {A : Nat → Nat → Bool} {v b t k lam : Nat} (h : IsTDesign A v b t k lam)
    (htv : t ≤ v) (hl : 0 < lam) : 0 < b := by
  apply Nat.pos_of_ne_zero
  intro e
  rw [← h.cover_eq _ (cnt_firstN htv), e] at hl
  exact absurd hl (Nat.lt_irrefl 0)

theorem ray_chaudhuri_wilson_lam {A : Nat → Nat → Bool} {v b s k lam : Nat}
    (h : IsTDesign A v b (2*s) k lam) (hk : 2*s ≤ k) (hv : k + s ≤ v) (hl : 0 < lam) : C v s ≤ b :=
  ray_chaudhuri_wilson h hk hv
    (blocks_pos h (Nat.le_trans hk (Nat.le_trans (Nat.le_add_right k s) hv)) hl)

theorem fisher_from_rcw {A : Nat → Nat → Bool} {v b k lam : Nat} (h : Is2Design A v b k lam)
    (hk : 2 ≤ k) (hkv : k < v) (hb : 0 < b) : v ≤ b := by
  have := ray_chaudhuri_wilson (s := 1) (tdesign_two_iff.2 h) hk hkv hb
  rw [C_one] at this; exact this

noncomputable def derivedT (A : Nat → Nat → Bool) (w b : Nat) : Nat → Nat → Bool :=
  fun p i => A p (enum b (fun j => A w j) i)

noncomputable def residualT (A : Nat → Nat → Bool) (w b : Nat) : Nat → Nat → Bool :=
  fun p i => A p (enum b (fun j => !(A w j)) i)

noncomputable def cutN (w : Nat) (X : Nat → Bool) : Nat → Bool := fun p => X p && Nat.ble (p+1) w

theorem cutN_lt {w p : Nat} (h : p < w) (X : Nat → Bool) : cutN w X p = X p := by
  show (X p && Nat.ble (p+1) w) = X p
  rw [Nat.ble_eq_true_of_le h]; cases X p <;> rfl
theorem cutN_last (w : Nat) (X : Nat → Bool) : cutN w X w = false := by
  show (X w && Nat.ble (w+1) w) = false
  cases hb : Nat.ble (w+1) w with
  | false => cases X w <;> rfl
  | true => exact absurd (Nat.le_of_ble_eq_true hb) (Nat.not_succ_le_self w)
theorem cnt_cutN (w : Nat) (X : Nat → Bool) : cnt (w+1) (cutN w X) = cnt w X := by
  show cnt w (cutN w X) + (cutN w X w).toNat = _
  rw [cutN_last, cnt_congr (fun p hp => cutN_lt hp X)]; rfl
theorem incl_cutN (w : Nat) (X Y : Nat → Bool) : incl (w+1) (cutN w X) Y = incl w X Y := by
  show (incl w (cutN w X) Y && (!(cutN w X w) || Y w)) = _
  rw [cutN_last, incl_congr (fun p hp => cutN_lt hp X) (fun _ _ => rfl)]
  cases incl w X Y <;> rfl

theorem derivedT_design {A : Nat → Nat → Bool} {w b t k lam : Nat}
    (h : IsTDesign A (w+1) b (t+1) (k+1) lam) :
    IsTDesign (derivedT A w b) w (cnt b (fun j => A w j)) t k lam where
  size_eq := fun i hi => by
    obtain ⟨hj, hA⟩ := enum_spec hi
    have h1 : cnt w (fun p => A p (enum b (fun j => A w j) i)) + (A w (enum b (fun j => A w j) i)).toNat
        = k+1 := h.size_eq _ hj
    have hA' : A w (enum b (fun j => A w j) i) = true := hA
    rw [hA'] at h1
    exact Nat.succ.inj h1
  cover_eq := fun X hX => by
    have hc : cnt (w+1) (ins w (cutN w X)) = t+1 := by
      rw [cnt_ins (Nat.lt_succ_self w) (cutN_last w X), cnt_cutN, hX]
    rw [← h.cover_eq _ hc, cover_ins (Nat.lt_succ_self w)]
    show cnt (cnt b (fun j => A w j)) (fun i => incl w X (fun p => A p (enum b (fun j => A w j) i))) = _
    rw [cnt_enum b (fun j => A w j) (fun j => incl w X (fun p => A p j))]
    exact cnt_congr (fun j _ => by rw [incl_cutN])

theorem residualT_design {A : Nat → Nat → Bool} {w b t k lam : Nat}
    (h : IsTDesign A (w+1) b (t+1) k lam) (hk : t+1 ≤ k) :
    IsTDesign (residualT A w b) w (cnt b (fun j => !(A w j))) t k (lamT A (w+1) b t - lam) where
  size_eq := fun i hi => by
    obtain ⟨hj, hA⟩ := enum_spec hi
    have h1 : cnt w (fun p => A p (enum b (fun j => !(A w j)) i))
        + (A w (enum b (fun j => !(A w j)) i)).toNat = k := h.size_eq _ hj
    have hA' : (!(A w (enum b (fun j => !(A w j)) i))) = true := hA
    rw [not_true_false hA'] at h1
    exact h1
  cover_eq := fun X hX => by
    have hc : cnt (w+1) (ins w (cutN w X)) = t+1 := by
      rw [cnt_ins (Nat.lt_succ_self w) (cutN_last w X), cnt_cutN, hX]
    have h1 := h.cover_eq _ hc
    rw [cover_ins (Nat.lt_succ_self w)] at h1
    have h2 := cover_eq_lamT h hk (Nat.le_succ t) (X := cutN w X) (by rw [cnt_cutN, hX])
    show cnt (cnt b (fun j => !(A w j))) (fun i => incl w X (fun p => A p (enum b (fun j => !(A w j)) i)))
      = _
    rw [cnt_enum b (fun j => !(A w j)) (fun j => incl w X (fun p => A p j))]
    symm
    apply nsub_eq_of_eq_add
    rw [← h2, ← h1]
    apply zcast_inj
    rw [Int.natCast_add, cover, cnt_S, cnt_S, cnt_S, ← S_add]
    apply S_congr
    intro j _
    rw [incl_cutN]
    cases A w j <;> cases incl w X (fun p => A p j) <;> rfl

theorem ray_chaudhuri_wilson_odd {A : Nat → Nat → Bool} {w b s k lam : Nat}
    (h : IsTDesign A (w+1) b (2*s+1) k lam) (hk : 2*s+1 ≤ k) (hv : k + s ≤ w) (hb : 0 < b) :
    2 * C w s ≤ b := by
  cases k with
  | zero => exact absurd hk (Nat.not_succ_le_zero _)
  | succ k =>
    have hk' : 2*s ≤ k := Nat.le_of_succ_le_succ hk
    have hkw : k+1 ≤ w := Nat.le_trans (Nat.le_add_right _ s) hv

    have hsplit : cnt b (fun j => !(A w j)) + cnt b (fun j => A w j) = b := cnt_not b _
    have d1 : 0 < cnt b (fun j => A w j) := by
      obtain ⟨g, hg, hg0⟩ := bet_pos h hk hb (p := 1) (q := 0) (Nat.succ_le_succ (Nat.zero_le k))
        (Nat.le_succ_of_le hkw) (Nat.succ_le_succ (Nat.zero_le _))
      have h1 : cnt (w+1) (ins w noneB) = 1 := by
        rw [cnt_ins (Nat.lt_succ_self w) rfl, cnt_noneB]
      have h2 := cover_eq_lamT h hk (Nat.succ_le_succ (Nat.zero_le _)) h1
      have h3 : cover A (w+1) b (ins w noneB) = cnt b (fun j => A w j) := by
        rw [cover_ins (Nat.lt_succ_self w)]
        exact cnt_congr (fun j _ => by
          rw [incl_empty (cnt_noneB (w+1))]; cases A w j <;> rfl)
      rw [← h3, h2]
      have h4 : (lamT A (w+1) b 1 : Int) = g := hg
      rw [zcast_inj h4]; exact hg0
    have d2 : 0 < cnt b (fun j => !(A w j)) := by
      obtain ⟨g, hg, hg0⟩ := bet_pos h hk hb (p := 0) (q := 1) (Nat.zero_le _)
        (Nat.succ_le_succ hkw) (by rw [Nat.zero_add]; exact Nat.succ_le_succ (Nat.zero_le _))
      have h1 : cnt (w+1) (ins w noneB) = 1 := by
        rw [cnt_ins (Nat.lt_succ_self w) rfl, cnt_noneB]
      have h2 := missing_eq h hk 1 0 noneB (ins w noneB)
        (by rw [Nat.zero_add]; exact Nat.succ_le_succ (Nat.zero_le _)) (cnt_noneB _) h1
        (fun _ _ e => nomatch e)
      rw [hg] at h2
      have h3 : missing A (w+1) b noneB (ins w noneB) = cnt b (fun j => !(A w j)) := by
        apply cnt_congr
        intro j _
        rw [incl_empty (cnt_noneB (w+1)), incl_ins (Nat.lt_succ_self w), incl_empty (cnt_noneB (w+1))]
        cases A w j <;> rfl
      rw [← h3, zcast_inj h2]; exact hg0
    have b1 := ray_chaudhuri_wilson (derivedT_design h) hk'
      (Nat.le_trans (Nat.add_le_add_right (Nat.le_succ k) s) hv) d1
    have b2 := ray_chaudhuri_wilson (residualT_design h hk) (Nat.le_of_succ_le hk) hv d2
    rw [Nat.two_mul, ← hsplit]
    exact Nat.add_le_add b2 b1

noncomputable def coSub (v s : Nat) : Nat → Nat → Bool := fun p j => !(ksub v s j p)

theorem coSub_design (v s t : Nat) : IsTDesign (coSub v s) v (C v s) t (v - s) (C (v - t) s) where
  size_eq j hj := by
    have h1 := cnt_not v (ksub v s j)
    rw [ksub_card v s j hj] at h1
    exact (nsub_eq_of_eq_add h1.symm).symm
  cover_eq X hX := by
    have hc : cnt v (fun p => !(X p)) = v - t := by
      have h1 := cnt_not v X
      rw [hX] at h1
      exact (nsub_eq_of_eq_add h1.symm).symm
    rw [← hc]
    apply zcast_inj
    rw [← sub_count v s (fun p => !(X p))]
    show ((cnt (C v s) (fun j => incl v X (fun p => !(ksub v s j p))) : Nat) : Int) = _
    rw [cnt_S]
    apply S_congr
    intro j _
    congr 1
    have flip : ∀ {Y Z : Nat → Bool}, incl v Y (fun p => !(Z p)) = true →
        incl v Z (fun p => !(Y p)) = true := by
      intro Y Z h
      apply incl_iff.2
      intro p hp hz
      cases hy : Y p with
      | false => rfl
      | true =>
        have h1 : (!(Z p)) = true := incl_iff.1 h p hp hy
        rw [hz] at h1; exact nomatch h1
    exact bool_eq_of_iff ⟨flip, flip⟩

theorem C_pos {n m : Nat} (h : m ≤ n) : 0 < C n m := by
  obtain ⟨d, hd⟩ := Nat.le.dest h
  apply Nat.pos_of_ne_zero
  intro e
  have h1 := C_fact m d
  rw [hd, e, Nat.zero_mul] at h1
  exact absurd (fact_pos n) (by rw [← h1]; exact Nat.lt_irrefl 0)

theorem rcw_sharp {v s : Nat} (h : 3 * s ≤ v) :
    ∃ A k lam, IsTDesign A v (C v s) (2*s) k lam ∧ 2 * s ≤ k ∧ k + s ≤ v ∧ 0 < C v s := by
  have hs : s ≤ v := Nat.le_trans (by
    have h1 := Nat.mul_le_mul (show 1 ≤ 3 by decide) (Nat.le_refl s)
    rw [Nat.one_mul] at h1; exact h1) h
  refine ⟨coSub v s, v - s, _, coSub_design v s (2*s), ?_, ?_, C_pos hs⟩
  · obtain ⟨d, hd⟩ := Nat.le.dest h
    have e : v = 2 * s + d + s := by
      rw [← hd]
      exact zcast_inj (ring2 (s:Int) (d:Int) (fun s d => 3 * s + d) (fun s d => 2 * s + d + s) rfl)
    rw [nsub_eq_of_eq_add e]; exact Nat.le_add_right _ _
  · rw [nsub_add_cancel hs]; exact Nat.le_refl v

end DesignKit
