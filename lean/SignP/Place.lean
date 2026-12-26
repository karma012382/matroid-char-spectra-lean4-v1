import SignP.NZ
set_option genInjectivity false
set_option genCtorIdx false
namespace SignP
open LiftP DesignKit

def mapL {α β : Type} (f : α → β) : List α → List β
  | [] => []
  | x :: l => f x :: mapL f l
theorem mapL_len {α β : Type} (f : α → β) : ∀ l, (mapL f l).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (mapL_len f l)
theorem mem_mapL {α β : Type} (f : α → β) {x : α} : ∀ {l : List α}, x ∈ l → f x ∈ mapL f l
  | _ :: _, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_mapL f h')
theorem mapL_mem {α β : Type} {f : α → β} {y : β} : ∀ {l : List α}, y ∈ mapL f l → ∃ x, y = f x
  | x :: _, h => by
    cases h with
    | head => exact ⟨x, rfl⟩
    | tail _ h' => exact mapL_mem h'

theorem pt_ok' (P : Prog) (i : Nat) : (pt P i).ok P := by
  cases Nat.lt_or_ge i (nP P) with
  | inl h => exact pts_ok (nthD_in _ h)
  | inr h =>
    have : ∀ (l : List Lab) (i : Nat), l.length ≤ i → nthD .O l i = .O := by
      intro l
      induction l with
      | nil => intro i _; rfl
      | cons x l ih => intro i h; cases i with
        | zero => exact absurd h (Nat.not_succ_le_zero _)
        | succ i => exact ih i (Nat.le_of_succ_le_succ h)
    show (nthD .O (pts P) i).ok P
    rw [this _ _ h]; exact trivial

def sl (x y : Lab) : Bool := match x with
  | .O => false
  | .A _ _ => match y with
    | .O => false
    | .A _ _ => true
    | .B _ _ => false
    | .C _ _ => false
  | .B _ _ => match y with
    | .O => false
    | .A _ _ => false
    | .B _ _ => true
    | .C _ _ => false
  | .C _ _ => match y with
    | .O => false
    | .A _ _ => false
    | .B _ _ => false
    | .C _ _ => true
theorem sl_same {x y : Lab} (h : sl x y = true) : sameLine x y := by
  cases x <;> cases y <;> first | exact trivial | exact Bool.noConfusion h
theorem same_sl {x y : Lab} (h : sameLine x y) : sl x y = true := by
  cases x <;> cases y <;> first | rfl | exact h.elim

section
variable {R : Type} (S : CR R) (P : Prog) (v : Nat → R)

def oneF : Fm R := ⟨S.one, fun _ => 0⟩

def fP (x y : Lab) : Fm R := bif sl x y && !eqL x y then dif S P v x y else oneF S
def fC (x y z : Lab) : Cls → Fm R
  | .Z => oneF S
  | .U => oneF S
  | .D12 => oneF S
  | .D13 => oneF S
  | .D23 => oneF S
  | .T123 => tri S P v x y z
  | .T132 => tri S P v x z y
  | .T213 => tri S P v y x z
  | .T231 => tri S P v y z x
  | .T312 => tri S P v z x y
  | .T321 => tri S P v z y x

def fT (x y z : Lab) : Fm R := bif nbL P x y z then oneF S else fC S P v x y z (clsT x.ty y.ty z.ty)

def lsP : List (Fm R) := mapL (fun x : Nat × Nat => fP S P v (pt P x.1) (pt P x.2)) (prs (nP P))
def lsT : List (Fm R) := mapL (fun x : Nat × Nat × Nat => fT S P v (pt P x.1) (pt P x.2.1) (pt P x.2.2)) (tps (nP P))

variable {S P v}

theorem nz_fP (h1 : S.one ≠ S.zero) (HI : P.Idx) {x y : Lab} (hx : x.ok P) (hy : y.ok P) : NZ S (nT P) (fP S P v x y) := by
  unfold fP
  cases h : sl x y with
  | false => exact Or.inr h1
  | true => cases h' : eqL x y with
    | true => exact Or.inr h1
    | false => exact nz_pair h1 HI hx hy (sl_same h) (fun e => by rw [e, eqL_refl] at h'; exact Bool.noConfusion h')

theorem nz_fT (h1 : S.one ≠ S.zero) (HI : P.Idx) (HV : P.Val S v) (HG : P.Gen S v) {x y z : Lab}
    (hx : x.ok P) (hy : y.ok P) (hz : z.ok P) : NZ S (nT P) (fT S P v x y z) := by
  unfold fT
  cases h : nbL P x y z with
  | true => exact Or.inr h1
  | false =>
    cases x <;> cases y <;> cases z <;>
      first
      | exact Bool.noConfusion h
      | exact Or.inr h1
      | exact nz_tri h1 HI HV HG hx hy hz h
      | exact nz_tri h1 HI HV HG hx hz hy h
      | exact nz_tri h1 HI HV HG hy hx hz h
      | exact nz_tri h1 HI HV HG hy hz hx h
      | exact nz_tri h1 HI HV HG hz hx hy h
      | exact nz_tri h1 HI HV HG hz hy hx h

theorem weak_of (h1 : S.one ≠ S.zero) (HV : P.Val S v) {τ : Nat → R}
    (h : ∀ f, f ∈ lsP S P v → ev S τ (nT P) f ≠ S.zero) : Weak S P (fun x => ev S τ (nT P) (kF S P v x)) where
  one := h1
  col m s g r g' r' _ hb hc hi := col_ev S P v τ HV (nT P) m s g r g' r' hb hc hi
  inj x y hx hy hl he := by
    have key : ∀ i j : Fin (nP P), i.val < j.val → sameLine (pt P i.val) (pt P j.val) →
        ev S τ (nT P) (kF S P v (pt P i.val)) = ev S τ (nT P) (kF S P v (pt P j.val)) → False := by
      intro i j hij hl he
      have h2 := h _ (mem_mapL (fun x : Nat × Nat => fP S P v (pt P x.1) (pt P x.2)) (prs_mem hij j.isLt))
      have h2 : ev S τ (nT P) (fP S P v (pt P i.val) (pt P j.val)) ≠ S.zero := h2
      unfold fP at h2
      have hn : eqL (pt P i.val) (pt P j.val) = false := by
        cases hb : eqL (pt P i.val) (pt P j.val) with
        | false => rfl
        | true => exact absurd (congrArg Fin.val (pt_inj P (eqL_eq hb))) (Nat.ne_of_lt hij)
      rw [same_sl hl, hn] at h2
      apply h2
      show ev S τ (nT P) (fsub S _ _) = S.zero
      rw [ev_sub, he]; exact S.add_neg _
    obtain ⟨i, ei⟩ := pt_sur hx
    obtain ⟨j, ej⟩ := pt_sur hy
    subst ei; subst ej
    cases Nat.lt_or_ge i.val j.val with
    | inl hl' => exact (key i j hl' hl he).elim
    | inr hg => cases Nat.eq_or_lt_of_le hg with
      | inl e => rw [e]
      | inr hl' =>
        refine (key j i hl' ?_ he.symm).elim
        exact sl_same (by
          have h3 := same_sl hl
          revert h3
          cases pt P i.val <;> cases pt P j.val <;> exact id)

theorem nz12 {u v w : V3 R} (h : det3 S.op u v w ≠ S.zero) : det3 S.op v u w ≠ S.zero := by
  rw [det_swap12 S u v w]; exact neg_nz h
theorem nz23 {u v w : V3 R} (h : det3 S.op u v w ≠ S.zero) : det3 S.op u w v ≠ S.zero := by
  rw [det_swap23 S u v w]; exact neg_nz h

def Good (S : CR R) (P : Prog) (κ : Lab → R) : Prop :=
  ∀ x y z : Fin (nP P), nbF P x y z = false ↔
    det3 S.op (vecL S κ (pt P x.val)) (vecL S κ (pt P y.val)) (vecL S κ (pt P z.val)) ≠ S.zero

theorem good_of (h1 : S.one ≠ S.zero) (HV : P.Val S v) {τ : Nat → R}
    (h : ∀ f, f ∈ lsP S P v → ev S τ (nT P) f ≠ S.zero) (h' : ∀ f, f ∈ lsT S P v → ev S τ (nT P) f ≠ S.zero) :
    Good S P (fun x => ev S τ (nT P) (kF S P v x)) := by
  have W := weak_of h1 HV h
  generalize hκ : (fun x => ev S τ (nT P) (kF S P v x)) = κ at W ⊢
  have ne : ∀ {u v : Lab}, u = v → eqL u v = false → False := fun e h => by
    rw [e, eqL_refl] at h; exact Bool.noConfusion h
  have ht : ∀ a b c, S.add (κ a) (κ b) = κ c → ev S τ (nT P) (tri S P v a b c) = S.zero := fun a b c e => by
    rw [← hκ] at e; exact (ev_tri S P v τ a b c (nT P)).2 e
  have srt : ∀ x y z : Fin (nP P), x.val < y.val → y.val < z.val → nbF P x y z = false →
      det3 S.op (vecL S κ (pt P x.val)) (vecL S κ (pt P y.val)) (vecL S κ (pt P z.val)) ≠ S.zero := by
    intro x y z hxy hyz hn h0
    have h2 := h' _ (mem_mapL (fun x : Nat × Nat × Nat => fT S P v (pt P x.1) (pt P x.2.1) (pt P x.2.2)) (tps_mem hxy hyz z.isLt))
    have h2 : ev S τ (nT P) (fT S P v (pt P x.val) (pt P y.val) (pt P z.val)) ≠ S.zero := h2
    unfold nbF at hn
    unfold fT at h2
    rw [hn] at h2
    have hx := pt_ok P x
    have hy := pt_ok P y
    have hz := pt_ok P z
    have h3 := (det_cls S h1 _ _ _ _ _ _).1 h0
    clear h0
    revert hn h2 hx hy hz h3
    generalize pt P x.val = a
    generalize pt P y.val = b
    generalize pt P z.val = c
    intro hn h2 hx hy hz h3
    cases a <;> cases b <;> cases c <;>
      first
      | exact Bool.noConfusion hn
      | exact h3
      | exact ne (W.inj _ _ hx hy trivial h3) hn
      | exact ne (W.inj _ _ hx hz trivial h3) hn
      | exact ne (W.inj _ _ hy hz trivial h3) hn
      | exact h2 (ht _ _ _ h3)
  have all := sort_fin (fun x y z : Fin (nP P) => nbF P x y z = false →
      det3 S.op (vecL S κ (pt P x.val)) (vecL S κ (pt P y.val)) (vecL S κ (pt P z.val)) ≠ S.zero)
    (fun x y z h hn => nz12 (h ((nb12 P _ _ _).symm.trans hn))) (fun x y z h hn => nz23 (h ((nb23 P _ _ _).symm.trans hn))) srt
  have same : ∀ x z, nbF P x x z = true := fun x z => nb_same P _ _
  intro x y z
  constructor
  · intro hn
    have n12 : x ≠ y := fun e => by rw [e, same] at hn; exact Bool.noConfusion hn
    have n23 : y ≠ z := fun e => by
      have h4 : nbF P y z x = false := ((nb23 P _ _ _).symm.trans ((nb12 P _ _ _).symm.trans hn) : nbL P _ _ _ = false)
      rw [e, same] at h4; exact Bool.noConfusion h4
    have n13 : x ≠ z := fun e => by
      have h4 : nbF P x z y = false := (nb23 P _ _ _).trans hn
      rw [e, same] at h4; exact Bool.noConfusion h4
    exact all x y z n12 n13 n23 hn
  · intro h3
    cases hn : nbF P x y z with
    | false => rfl
    | true => exact absurd (W.zero (pt_ok P x) (pt_ok P y) (pt_ok P z) hn) h3

variable (D : Dm S)
include D

theorem place_pairs (h1 : S.one ≠ S.zero) (HI : P.Idx) (HV : P.Val S v) {m : Nat} (h : AtLeast R m) (hm : C2 (nP P) < m) :
    ∃ κ, Weak S P κ := by
  obtain ⟨τ, hτ⟩ := greedy D h (nT P) (lsP S P v) (by unfold lsP; rw [mapL_len, prs_len]; exact hm)
    (fun f hf => by obtain ⟨x, e⟩ := mapL_mem hf; rw [e]; exact nz_fP h1 HI (pt_ok' P _) (pt_ok' P _))
  exact ⟨_, weak_of h1 HV hτ⟩

theorem place_all (h1 : S.one ≠ S.zero) (HI : P.Idx) (HV : P.Val S v) (HG : P.Gen S v) {m : Nat} (h : AtLeast R m)
    (hm : C2 (nP P) + C3 (nP P) < m) : ∃ κ, Good S P κ := by
  obtain ⟨τ, hτ⟩ := greedy D h (nT P) (lsP S P v ++ lsT S P v)
    (by rw [len_app]; unfold lsP lsT; rw [mapL_len, prs_len, mapL_len, tps_len]; exact hm)
    (fun f hf => (mem_app hf).elim
      (fun hf => by obtain ⟨x, e⟩ := mapL_mem hf; rw [e]; exact nz_fP h1 HI (pt_ok' P _) (pt_ok' P _))
      (fun hf => by obtain ⟨x, e⟩ := mapL_mem hf; rw [e]; exact nz_fT h1 HI HV HG (pt_ok' P _) (pt_ok' P _) (pt_ok' P _)))
  exact ⟨_, good_of h1 HV (fun f hf => hτ f (mem_appL _ hf)) (fun f hf => hτ f (mem_appR _ hf))⟩

end
end SignP
