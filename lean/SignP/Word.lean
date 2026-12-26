import SignP.Chain
set_option genInjectivity false
set_option genCtorIdx false
namespace SignP
open LiftP DesignKit

def hf (m : Nat) : Nat := (dvm 2 m).1
def bt (m : Nat) : Nat := (dvm 2 m).2
theorem hf_bt (m : Nat) : m = 2 * hf m + bt m := (dvm_spec (Nat.succ_pos 1) m).1
theorem bt_lt (m : Nat) : bt m < 2 := (dvm_spec (Nat.succ_pos 1) m).2
theorem two_hf (m : Nat) : 2 * hf m = hf m + hf m := by rw [Nat.mul_comm, Nat.mul_two]

def wordF : Nat → Nat → List Stp
  | 0, _ => []
  | f+1, m => bif Nat.ble m 1 then [] else wordF f (hf m) ++ (bif Nat.beq (bt m) 0 then [.D] else [.D, .S])
def lgF : Nat → Nat → Nat
  | 0, _ => 0
  | f+1, m => bif Nat.ble m 1 then 0 else lgF f (hf m) + 1
def pcF : Nat → Nat → Nat
  | 0, _ => 0
  | f+1, m => bif Nat.ble m 1 then m else pcF f (hf m) + bt m

def lg (m : Nat) : Nat := lgF m m

def pc (m : Nat) : Nat := pcF m m

def word (m : Nat) : List Stp := wordF m m

theorem hf_lt {m : Nat} (h : 2 ≤ m) : hf m < m := by
  have e := hf_bt m
  have h1 : 0 < hf m := by
    cases Nat.eq_zero_or_pos (hf m) with
    | inr h => exact h
    | inl h0 =>
      rw [h0] at e
      have e' : m = bt m := e.trans (Nat.zero_add _)
      exact absurd (bt_lt m) (Nat.not_lt_of_le (by rw [← e']; exact h))
  refine Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right h1) ?_
  rw [← two_hf]
  exact Nat.le_trans (Nat.le_add_right _ (bt m)) (Nat.le_of_eq e.symm)
theorem hf_pos {m : Nat} (h : 2 ≤ m) : 0 < hf m := by
  cases Nat.eq_zero_or_pos (hf m) with
  | inr h => exact h
  | inl h0 =>
    have e := hf_bt m
    rw [h0] at e
    have e' : m = bt m := e.trans (Nat.zero_add _)
    exact absurd (bt_lt m) (Nat.not_lt_of_le (by rw [← e']; exact h))
theorem ble1 {m : Nat} (h : Nat.ble m 1 = false) : 2 ≤ m := by
  cases Nat.lt_or_ge 1 m with
  | inl h => exact h
  | inr h' => exact absurd (Nat.ble_eq_true_of_le h') (fun e => btf e h)
theorem hf_fuel {f m : Nat} (h : m ≤ f+1) (h2 : 2 ≤ m) : hf m ≤ f := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (hf_lt h2) h)

theorem pcF_fuel : ∀ {f f' m : Nat}, m ≤ f → m ≤ f' → pcF f m = pcF f' m
  | 0, 0, _, _, _ => rfl
  | 0, f'+1, m, h, _ => by
    have e : m = 0 := Nat.le_antisymm h (Nat.zero_le _)
    rw [e]; rfl
  | f+1, 0, m, _, h => by
    have e : m = 0 := Nat.le_antisymm h (Nat.zero_le _)
    rw [e]; rfl
  | f+1, f'+1, m, h, h' => by
    show (bif Nat.ble m 1 then m else pcF f (hf m) + bt m) = (bif Nat.ble m 1 then m else pcF f' (hf m) + bt m)
    cases hb : Nat.ble m 1 with
    | true => rfl
    | false => rw [pcF_fuel (hf_fuel h (ble1 hb)) (hf_fuel h' (ble1 hb))]
theorem lgF_fuel : ∀ {f f' m : Nat}, m ≤ f → m ≤ f' → lgF f m = lgF f' m
  | 0, 0, _, _, _ => rfl
  | 0, f'+1, m, h, _ => by
    have e : m = 0 := Nat.le_antisymm h (Nat.zero_le _)
    rw [e]; rfl
  | f+1, 0, m, _, h => by
    have e : m = 0 := Nat.le_antisymm h (Nat.zero_le _)
    rw [e]; rfl
  | f+1, f'+1, m, h, h' => by
    show (bif Nat.ble m 1 then 0 else lgF f (hf m) + 1) = (bif Nat.ble m 1 then 0 else lgF f' (hf m) + 1)
    cases hb : Nat.ble m 1 with
    | true => rfl
    | false => rw [lgF_fuel (hf_fuel h (ble1 hb)) (hf_fuel h' (ble1 hb))]

theorem le_of_add10 {a b : Nat} (h : a + 10 ≤ b + 10) : a ≤ b := by
  have go : ∀ k, a + k ≤ b + k → a ≤ b := fun k => by
    induction k with
    | zero => exact id
    | succ k ih => exact fun h => ih (Nat.le_of_succ_le_succ h)
  exact go 10 h

theorem hf_uniq {m k b : Nat} (e : m = 2 * k + b) (hb : b < 2) : hf m = k ∧ bt m = b :=
  divmod_unique (bt_lt m) hb ((hf_bt m).symm.trans e)

theorem pc_rec {k b : Nat} (hk : 1 ≤ k) (hb : b < 2) : pc (2 * k + b) = pc k + b := by
  have h2 : 2 ≤ 2 * k + b := Nat.le_trans (Nat.mul_le_mul_left 2 hk) (Nat.le_add_right _ _)
  obtain ⟨e1, e2⟩ := hf_uniq (m := 2 * k + b) rfl hb
  unfold pc
  generalize hm : 2 * k + b = m at *
  cases m with
  | zero => exact absurd h2 (Nat.not_succ_le_zero _)
  | succ f =>
    show (bif Nat.ble (f+1) 1 then f+1 else pcF f (hf (f+1)) + bt (f+1)) = pcF k k + b
    have hn : Nat.ble (f+1) 1 = false := by
      cases hc : Nat.ble (f+1) 1 with
      | false => rfl
      | true => exact absurd (Nat.le_of_ble_eq_true hc) (Nat.not_le_of_lt h2)
    rw [hn, e1, e2]
    show pcF f k + b = pcF k k + b
    rw [pcF_fuel (by rw [← e1]; exact hf_fuel (Nat.le_refl _) h2) (Nat.le_refl k)]

theorem lgF_spec : ∀ {f m : Nat}, 0 < m → m ≤ f → 2 ^ lgF f m ≤ m ∧ m < 2 ^ (lgF f m + 1)
  | 0, m, h0, h => absurd h (Nat.not_le_of_lt h0)
  | f+1, m, h0, h => by
    show 2 ^ (bif Nat.ble m 1 then 0 else lgF f (hf m) + 1) ≤ m ∧ m < 2 ^ ((bif Nat.ble m 1 then 0 else lgF f (hf m) + 1) + 1)
    cases hb : Nat.ble m 1 with
    | true => exact ⟨h0, Nat.lt_succ_of_le (Nat.le_of_ble_eq_true hb)⟩
    | false =>
      have h2 := ble1 hb
      obtain ⟨a, b⟩ := lgF_spec (hf_pos h2) (hf_fuel h h2)
      have e := hf_bt m
      have hb := bt_lt m
      constructor
      · show 2 ^ lgF f (hf m) * 2 ≤ m
        rw [e, Nat.mul_comm]
        refine Nat.le_trans (Nat.mul_le_mul_left 2 ?_) (Nat.le_add_right _ _)
        rw [← e]; exact a
      · show m < 2 ^ (lgF f (hf m) + 1) * 2
        have h3 : 2 * (hf m + 1) ≤ 2 * 2 ^ (lgF f (hf m) + 1) := Nat.mul_le_mul_left 2 b
        rw [Nat.mul_comm (2 ^ _)]
        refine Nat.lt_of_lt_of_le ?_ h3
        have h4 : 2 * hf m + bt m < 2 * hf m + 2 := Nat.add_lt_add_left hb _
        exact Nat.lt_of_le_of_lt (Nat.le_of_eq e) h4
theorem lg_spec {m : Nat} (h : 0 < m) : 2 ^ lg m ≤ m ∧ m < 2 ^ (lg m + 1) := lgF_spec h (Nat.le_refl m)

theorem pcF_le : ∀ (f m : Nat), pcF f m ≤ lgF f m + 1
  | 0, _ => Nat.zero_le _
  | f+1, m => by
    show (bif Nat.ble m 1 then m else pcF f (hf m) + bt m) ≤ (bif Nat.ble m 1 then 0 else lgF f (hf m) + 1) + 1
    cases hb : Nat.ble m 1 with
    | true => exact Nat.le_of_ble_eq_true hb
    | false => exact Nat.add_le_add (pcF_le f (hf m)) (Nat.le_of_lt_succ (bt_lt m))

theorem pc_le (m : Nat) : pc m ≤ lg m + 1 := pcF_le m m

theorem nthO_appL {w' : List Stp} : ∀ {w : List Stp} {g : Nat}, g < w.length → nthO (w ++ w') g = nthO w g
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: w, _+1, h => nthO_appL (w := w) (Nat.lt_of_succ_lt_succ h)
theorem nthO_appR {w' : List Stp} : ∀ (w : List Stp) (j : Nat), nthO (w ++ w') (w.length + j) = nthO w' j
  | [], j => by show nthO w' (0 + j) = _; rw [Nat.zero_add]
  | _ :: w, j => by
    show nthO (_ :: (w ++ w')) (w.length + 1 + j) = _
    rw [Nat.succ_add]; exact nthO_appR w j
theorem vl_app {w w' : List Stp} : ∀ {g : Nat}, g ≤ w.length → vl (w ++ w') g = vl w g
  | 0, _ => rfl
  | g+1, h => by
    obtain ⟨s, hs⟩ := nthO_lt h
    rw [vl_some hs, vl_some ((nthO_appL h).trans hs), vl_app (Nat.le_of_succ_le h)]

structure WSpec (m : Nat) (w : List Stp) : Prop where
  last : vl w w.length = m
  small : ∀ g, g < w.length → vl w g < m
  noC : ∀ g, nthO w g ≠ some .C

theorem spec_nil : WSpec 1 [] := ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => none_ne h⟩

theorem some_inj {s t : Stp} (h : some s = some t) : s = t :=
  congrArg (fun o : Option Stp => match o with
    | none => s
    | some x => x) h

theorem spec_D {m : Nat} {w : List Stp} (h : WSpec m w) (hm : 0 < m) : WSpec (m + m) (w ++ [.D]) := by
  have h0 : nthO (w ++ [.D]) w.length = some .D := nthO_appR w 0
  have hl : (w ++ [Stp.D]).length = w.length + 1 := len_app w [.D]
  refine ⟨?_, fun g hg => ?_, fun g hg => ?_⟩
  · rw [hl, vl_some h0, vl_app (Nat.le_refl _), h.last]; rfl
  · rw [hl] at hg
    have hle := Nat.le_of_lt_succ hg
    rw [vl_app hle]
    cases Nat.eq_or_lt_of_le hle with
    | inl e => rw [e, h.last]; exact Nat.lt_add_of_pos_right hm
    | inr l => exact Nat.lt_of_lt_of_le (h.small g l) (Nat.le_add_right _ _)
  · have hlt := nthO_some hg
    rw [hl] at hlt
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with
    | inl e => rw [e, h0] at hg; exact Stp.noConfusion (some_inj hg)
    | inr l => rw [nthO_appL l] at hg; exact h.noC g hg
theorem spec_S {m : Nat} {w : List Stp} (h : WSpec m w) : WSpec (m + 1) (w ++ [.S]) := by
  have h0 : nthO (w ++ [.S]) w.length = some .S := nthO_appR w 0
  have hl : (w ++ [Stp.S]).length = w.length + 1 := len_app w [.S]
  refine ⟨?_, fun g hg => ?_, fun g hg => ?_⟩
  · rw [hl, vl_some h0, vl_app (Nat.le_refl _), h.last]; rfl
  · rw [hl] at hg
    have hle := Nat.le_of_lt_succ hg
    rw [vl_app hle]
    cases Nat.eq_or_lt_of_le hle with
    | inl e => rw [e, h.last]; exact Nat.lt_succ_self _
    | inr l => exact Nat.lt_succ_of_lt (h.small g l)
  · have hlt := nthO_some hg
    rw [hl] at hlt
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with
    | inl e => rw [e, h0] at hg; exact Stp.noConfusion (some_inj hg)
    | inr l => rw [nthO_appL l] at hg; exact h.noC g hg

theorem wcast {m m' : Nat} {w : List Stp} (e : m' = m) (h : WSpec m w) : WSpec m' w := by rw [e]; exact h

theorem app_DS : ∀ (w : List Stp), w ++ [Stp.D, Stp.S] = (w ++ [Stp.D]) ++ [Stp.S]
  | [] => rfl
  | s :: w => congrArg (List.cons s) (app_DS w)

theorem wordF_spec : ∀ {f m : Nat}, 0 < m → m ≤ f → WSpec m (wordF f m) ∧ (wordF f m).length + 1 = lgF f m + pcF f m
  | 0, m, h0, h => absurd h (Nat.not_le_of_lt h0)
  | f+1, m, h0, h => by
    show WSpec m (bif Nat.ble m 1 then [] else wordF f (hf m) ++ (bif Nat.beq (bt m) 0 then [.D] else [.D, .S])) ∧
      (bif Nat.ble m 1 then [] else wordF f (hf m) ++ (bif Nat.beq (bt m) 0 then [Stp.D] else [Stp.D, Stp.S])).length + 1
        = (bif Nat.ble m 1 then 0 else lgF f (hf m) + 1) + (bif Nat.ble m 1 then m else pcF f (hf m) + bt m)
    cases hb : Nat.ble m 1 with
    | true =>
      have e : m = 1 := Nat.le_antisymm (Nat.le_of_ble_eq_true hb) h0
      rw [e]; exact ⟨spec_nil, rfl⟩
    | false =>
      have h2 := ble1 hb
      obtain ⟨hs, hl⟩ := wordF_spec (hf_pos h2) (hf_fuel h h2)
      have em := hf_bt m
      rw [two_hf] at em
      have hD := spec_D hs (hf_pos h2)
      show WSpec m (wordF f (hf m) ++ (bif Nat.beq (bt m) 0 then [.D] else [.D, .S])) ∧
        (wordF f (hf m) ++ (bif Nat.beq (bt m) 0 then [Stp.D] else [Stp.D, Stp.S])).length + 1 = lgF f (hf m) + 1 + (pcF f (hf m) + bt m)
      cases lt2 (bt_lt m) with
      | inl e0 =>
        rw [e0] at em ⊢
        refine ⟨wcast em hD, ?_⟩
        show (wordF f (hf m) ++ [Stp.D]).length + 1 = _
        rw [len_app]
        show ((wordF f (hf m)).length + 1) + 1 = _
        rw [hl, Nat.succ_add]; rfl
      | inr e1 =>
        rw [e1] at em ⊢
        refine ⟨?_, ?_⟩
        · show WSpec m (wordF f (hf m) ++ [Stp.D, Stp.S])
          rw [app_DS]
          exact wcast em (spec_S hD)
        · show (wordF f (hf m) ++ [Stp.D, Stp.S]).length + 1 = _
          rw [len_app]
          show ((wordF f (hf m)).length + 1) + 2 = _
          rw [hl, Nat.succ_add]; rfl

theorem word_spec {m : Nat} (h : 0 < m) : WSpec m (word m) := (wordF_spec h (Nat.le_refl m)).1

theorem word_len {m : Nat} (h : 0 < m) : (word m).length + 1 = lg m + pc m := (wordF_spec h (Nat.le_refl m)).2

def wordP (p : Nat) : List Stp := bif Nat.beq p 2 then [.C, .S] else word p

theorem wordP_ok {p : Nat} (h : 2 ≤ p) : WOK p (wordP p) := by
  unfold wordP
  cases hb : Nat.beq p 2 with
  | true =>
    have e := Nat.eq_of_beq_eq_true hb
    subst e
    refine ⟨rfl, fun g hg => ?_, fun hg => Stp.noConfusion (some_inj hg)⟩
    have hl := nthO_some hg
    cases lt2 hl with
    | inl e => rw [e] at hg; exact Stp.noConfusion (some_inj hg)
    | inr e => rw [e] at hg; exact Stp.noConfusion (some_inj hg)
  | false =>
    have h3 : 2 < p := Nat.lt_of_le_of_ne h (fun e => Nat.ne_of_beq_eq_false hb e.symm)
    have w := word_spec (Nat.lt_of_lt_of_le (Nat.succ_pos 1) h)
    exact ⟨w.last, fun g hg => ⟨w.small g (nthO_some hg), h3⟩, fun _ => h3⟩

theorem lsA_len : ∀ K, (lsA K).length = 2 * K
  | 0 => rfl
  | K+1 => by show (lsA K).length + 2 = 2 * K + 2; rw [lsA_len K]
theorem slB_len (g : Nat) : ∀ n, (slB g n).length = n
  | 0 => rfl
  | n+1 => congrArg Nat.succ (slB_len g n)
theorem slC_len (g : Nat) : ∀ n, (slC g n).length = n
  | 0 => rfl
  | n+1 => congrArg Nat.succ (slC_len g n)

def szS (cy : Nat → Cyc) : Nat → Nat
  | 0 => 0
  | g+1 => (cy g).sz + szS cy g
theorem lsB_len (cy : Nat → Cyc) : ∀ G, (lsB cy G).length = szS cy G
  | 0 => rfl
  | G+1 => by show (slB G _ ++ lsB cy G).length = _; rw [len_app, slB_len, lsB_len cy G]; rfl
theorem lsC_len (cy : Nat → Cyc) : ∀ G, (lsC cy G).length = szS cy G
  | 0 => rfl
  | G+1 => by show (slC G _ ++ lsC cy G).length = _; rw [len_app, slC_len, lsC_len cy G]; rfl
theorem nP_eq (P : Prog) : nP P = 2 * P.K + (szS P.cy P.G + szS P.cy P.G) + 1 := by
  show (lsA P.K ++ (lsB P.cy P.G ++ lsC P.cy P.G)).length + 1 = _
  rw [len_app, len_app, lsA_len, lsB_len, lsC_len]

theorem szS_word {w : List Stp} (h : ∀ g, nthO w g ≠ some .C) : ∀ g, g ≤ w.length → szS (cyW w) g = 4 * g
  | 0, _ => rfl
  | g+1, hg => by
    show (cyW w g).sz + szS (cyW w) g = 4 * g + 4
    obtain ⟨s, hs⟩ := nthO_lt hg
    rw [szS_word h g (Nat.le_of_succ_le hg), cyW_some hs, Nat.add_comm]
    cases s with
    | D => rfl
    | S => rfl
    | C => exact absurd hs (h g)

theorem nP_word {w : List Stp} (h : ∀ g, nthO w g ≠ some .C) : nP (progW w) = 10 * w.length + 13 := by
  rw [nP_eq]
  show 2 * (w.length + 2) + ((cyW w (w.length + 1)).sz + ((cyW w w.length).sz + szS (cyW w) w.length) +
    ((cyW w (w.length + 1)).sz + ((cyW w w.length).sz + szS (cyW w) w.length))) + 1 = _
  rw [cyW_last, cyW_end, szS_word h _ (Nat.le_refl _)]
  show 2 * (w.length + 2) + ((2 + (2 + 4 * w.length)) + (2 + (2 + 4 * w.length))) + 1 = _
  generalize w.length = L
  induction L with
  | zero => rfl
  | succ L ih =>
    have e1 : 2 * (L + 1 + 2) = 2 * (L + 2) + 2 := rfl
    have e2 : 2 + (2 + 4 * (L+1)) = (2 + (2 + 4 * L)) + 4 := rfl
    rw [e1, e2]
    show _ = 10 * L + 10 + 13
    have e3 : ∀ a b : Nat, a + 2 + ((b + 4) + (b + 4)) + 1 = (a + (b + b) + 1) + 10 := fun a b => by
      show (a + 2 + ((b + 4) + b)) + 5 = (a + (b + b)) + 11
      rw [Nat.add_right_comm b 4 b]
      show (a + 2 + (b + b)) + 9 = _
      rw [Nat.add_right_comm a 2]
    rw [e3, ih]

def Np (p : Nat) : Nat := nP (progW (wordP p))

theorem Np_two : Np 2 = 29 := rfl
theorem Np_odd {p : Nat} (h2 : 2 ≤ p) (h : p ≠ 2) : Np p + 10 = 13 + 10 * (lg p + pc p) := by
  have h0 : 0 < p := Nat.lt_of_lt_of_le (Nat.succ_pos 1) h2
  unfold Np wordP
  rw [nbeqF h]
  show nP (progW (word p)) + 10 = _
  rw [nP_word (word_spec h0).noC, ← word_len h0, Nat.add_comm 13]; rfl

theorem Np_le {p : Nat} (h2 : 2 ≤ p) : Np p ≤ 20 * lg p + 13 := by
  cases Nat.decEq p 2 with
  | isTrue e => rw [e]; exact Nat.le_of_ble_eq_true rfl
  | isFalse h =>
    apply le_of_add10
    rw [Np_odd h2 h, Nat.add_comm 13]
    show 10 * (lg p + pc p) + 13 ≤ 20 * lg p + 10 + 13
    refine Nat.add_le_add_right ?_ 13
    have h1 : lg p + pc p ≤ lg p + (lg p + 1) := Nat.add_le_add_left (pc_le p) _
    refine Nat.le_trans (Nat.mul_le_mul_left 10 h1) (Nat.le_of_eq ?_)
    show 10 * (lg p + lg p) + 10 = 20 * lg p + 10
    rw [Nat.mul_add, dbl]
where
  dbl {a : Nat} : 10 * a + 10 * a = 20 * a := by
    induction a with
    | zero => rfl
    | succ a ih =>
      show (10 * a + 10) + (10 * a + 10) = 20 * a + 20
      rw [← ih]
      show (10 * a + 10 + 10 * a) + 10 = (10 * a + 10 * a) + 10 + 10
      rw [Nat.add_right_comm (10 * a) 10]

end SignP
