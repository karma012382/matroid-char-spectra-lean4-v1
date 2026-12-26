import SignP.Three
set_option genInjectivity false
set_option genCtorIdx false
namespace SignP
open LiftP DesignKit

section
variable {α : Type}

theorem mem_app {x : α} : ∀ {l l' : List α}, x ∈ l ++ l' → x ∈ l ∨ x ∈ l'
  | [], _, h => Or.inr h
  | y :: l, l', h => by
    have h' : x ∈ y :: (l ++ l') := h
    cases h' with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h2 => exact (mem_app h2).elim (fun h => Or.inl (List.Mem.tail _ h)) Or.inr
theorem mem_appL {x : α} : ∀ {l : List α} (l' : List α), x ∈ l → x ∈ l ++ l'
  | _ :: l, l', h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h2 => exact List.Mem.tail _ (mem_appL l' h2)
theorem mem_appR {x : α} : ∀ (l : List α) {l' : List α}, x ∈ l' → x ∈ l ++ l'
  | [], _, h => h
  | _ :: l, _, h => List.Mem.tail _ (mem_appR l h)
theorem len_app : ∀ (l l' : List α), (l ++ l').length = l.length + l'.length
  | [], l' => (Nat.zero_add _).symm
  | _ :: l, l' => by
    show (l ++ l').length + 1 = l.length + 1 + l'.length
    rw [len_app l l', Nat.succ_add]

def ND : List α → Prop
  | [] => True
  | x :: l => ¬ x ∈ l ∧ ND l

theorem ND.app : ∀ {l l' : List α}, ND l → ND l' → (∀ x, x ∈ l → x ∈ l' → False) → ND (l ++ l')
  | [], _, _, h', _ => h'
  | _ :: _, _, h, h', hd => ⟨fun hx => (mem_app hx).elim h.1 (hd _ (List.Mem.head _)),
      ND.app h.2 h' (fun y hy => hd y (List.Mem.tail _ hy))⟩

theorem nthD_in (d : α) : ∀ {l : List α} {i : Nat}, i < l.length → nthD d l i ∈ l
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => List.Mem.head _
  | _ :: _, _+1, h => List.Mem.tail _ (nthD_in d (Nat.lt_of_succ_lt_succ h))
theorem in_nthD (d : α) {x : α} : ∀ {l : List α}, x ∈ l → ∃ i, i < l.length ∧ nthD d l i = x
  | _ :: l, h => by
    cases h with
    | head => exact ⟨0, Nat.succ_pos _, rfl⟩
    | tail _ h' => obtain ⟨j, hj, e⟩ := in_nthD d h'; exact ⟨j+1, Nat.succ_lt_succ hj, e⟩
theorem ND.inj (d : α) : ∀ {l : List α}, ND l → ∀ {i j : Nat}, i < l.length → j < l.length →
    nthD d l i = nthD d l j → i = j
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | x :: l, h, 0, 0, _, _, _ => rfl
  | x :: l, h, 0, j+1, _, hj, e => by
    have e' : x = nthD d l j := e
    exact absurd (by rw [e']; exact nthD_in d (Nat.lt_of_succ_lt_succ hj)) h.1
  | x :: l, h, i+1, 0, hi, _, e => by
    have e' : nthD d l i = x := e
    exact absurd (by rw [← e']; exact nthD_in d (Nat.lt_of_succ_lt_succ hi)) h.1
  | x :: l, h, i+1, j+1, hi, hj, e =>
    congrArg Nat.succ (ND.inj d h.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) e)

end

def lsA : Nat → List Lab
  | 0 => []
  | m+1 => .A m true :: .A m false :: lsA m
def slB (g : Nat) : Nat → List Lab
  | 0 => []
  | r+1 => .B g r :: slB g r
def slC (g : Nat) : Nat → List Lab
  | 0 => []
  | r+1 => .C g r :: slC g r
def lsB (cy : Nat → Cyc) : Nat → List Lab
  | 0 => []
  | g+1 => slB g (cy g).sz ++ lsB cy g
def lsC (cy : Nat → Cyc) : Nat → List Lab
  | 0 => []
  | g+1 => slC g (cy g).sz ++ lsC cy g

def pts (P : Prog) : List Lab := .O :: (lsA P.K ++ (lsB P.cy P.G ++ lsC P.cy P.G))

def nP (P : Prog) : Nat := (pts P).length

def pt (P : Prog) (i : Nat) : Lab := nthD .O (pts P) i

theorem lsA_mem {x : Lab} : ∀ {K}, x ∈ lsA K → ∃ m s, x = .A m s ∧ m < K
  | K+1, h => by
    have h' : x ∈ Lab.A K true :: Lab.A K false :: lsA K := h
    cases h' with
    | head => exact ⟨K, true, rfl, Nat.lt_succ_self K⟩
    | tail _ h2 => cases h2 with
      | head => exact ⟨K, false, rfl, Nat.lt_succ_self K⟩
      | tail _ h3 => obtain ⟨m, s, e, hm⟩ := lsA_mem h3; exact ⟨m, s, e, Nat.lt_succ_of_lt hm⟩
theorem mem_lsA {m : Nat} {s : Bool} : ∀ {K}, m < K → Lab.A m s ∈ lsA K
  | 0, h => absurd h (Nat.not_lt_zero m)
  | K+1, h => by
    cases lt_cases_succ h with
    | inl hl => exact List.Mem.tail _ (List.Mem.tail _ (mem_lsA hl))
    | inr e => rw [e]; cases s with
      | true => exact List.Mem.head _
      | false => exact List.Mem.tail _ (List.Mem.head _)
theorem slB_mem {g : Nat} {x : Lab} : ∀ {n}, x ∈ slB g n → ∃ r, x = .B g r ∧ r < n
  | n+1, h => by
    have h' : x ∈ Lab.B g n :: slB g n := h
    cases h' with
    | head => exact ⟨n, rfl, Nat.lt_succ_self n⟩
    | tail _ h3 => obtain ⟨r, e, hm⟩ := slB_mem h3; exact ⟨r, e, Nat.lt_succ_of_lt hm⟩
theorem mem_slB {g r : Nat} : ∀ {n}, r < n → Lab.B g r ∈ slB g n
  | 0, h => absurd h (Nat.not_lt_zero r)
  | n+1, h => by
    cases lt_cases_succ h with
    | inl hl => exact List.Mem.tail _ (mem_slB hl)
    | inr e => rw [e]; exact List.Mem.head _
theorem slC_mem {g : Nat} {x : Lab} : ∀ {n}, x ∈ slC g n → ∃ r, x = .C g r ∧ r < n
  | n+1, h => by
    have h' : x ∈ Lab.C g n :: slC g n := h
    cases h' with
    | head => exact ⟨n, rfl, Nat.lt_succ_self n⟩
    | tail _ h3 => obtain ⟨r, e, hm⟩ := slC_mem h3; exact ⟨r, e, Nat.lt_succ_of_lt hm⟩
theorem mem_slC {g r : Nat} : ∀ {n}, r < n → Lab.C g r ∈ slC g n
  | 0, h => absurd h (Nat.not_lt_zero r)
  | n+1, h => by
    cases lt_cases_succ h with
    | inl hl => exact List.Mem.tail _ (mem_slC hl)
    | inr e => rw [e]; exact List.Mem.head _
theorem lsB_mem {cy : Nat → Cyc} {x : Lab} : ∀ {G}, x ∈ lsB cy G → ∃ g r, x = .B g r ∧ g < G ∧ r < (cy g).sz
  | G+1, h => by
    cases mem_app h with
    | inl h1 => obtain ⟨r, e, hr⟩ := slB_mem h1; exact ⟨G, r, e, Nat.lt_succ_self G, hr⟩
    | inr h1 => obtain ⟨g, r, e, hg, hr⟩ := lsB_mem h1; exact ⟨g, r, e, Nat.lt_succ_of_lt hg, hr⟩
theorem mem_lsB {cy : Nat → Cyc} {g r : Nat} : ∀ {G}, g < G → r < (cy g).sz → Lab.B g r ∈ lsB cy G
  | 0, h, _ => absurd h (Nat.not_lt_zero g)
  | G+1, h, hr => by
    cases lt_cases_succ h with
    | inl hl => exact mem_appR _ (mem_lsB hl hr)
    | inr e => subst e; exact mem_appL _ (mem_slB hr)
theorem lsC_mem {cy : Nat → Cyc} {x : Lab} : ∀ {G}, x ∈ lsC cy G → ∃ g r, x = .C g r ∧ g < G ∧ r < (cy g).sz
  | G+1, h => by
    cases mem_app h with
    | inl h1 => obtain ⟨r, e, hr⟩ := slC_mem h1; exact ⟨G, r, e, Nat.lt_succ_self G, hr⟩
    | inr h1 => obtain ⟨g, r, e, hg, hr⟩ := lsC_mem h1; exact ⟨g, r, e, Nat.lt_succ_of_lt hg, hr⟩
theorem mem_lsC {cy : Nat → Cyc} {g r : Nat} : ∀ {G}, g < G → r < (cy g).sz → Lab.C g r ∈ lsC cy G
  | 0, h, _ => absurd h (Nat.not_lt_zero g)
  | G+1, h, hr => by
    cases lt_cases_succ h with
    | inl hl => exact mem_appR _ (mem_lsC hl hr)
    | inr e => subst e; exact mem_appL _ (mem_slC hr)

def Lab.i1 : Lab → Nat
  | .O => 0
  | .A m _ => m
  | .B g _ => g
  | .C g _ => g
def Lab.i2 : Lab → Nat
  | .O => 0
  | .A _ _ => 0
  | .B _ r => r
  | .C _ r => r
def Lab.sg : Lab → Bool
  | .O => true
  | .A _ s => s
  | .B _ _ => true
  | .C _ _ => true

theorem nd_lsA : ∀ K, ND (lsA K)
  | 0 => trivial
  | K+1 => by
    refine ⟨fun h => ?_, fun h => ?_, nd_lsA K⟩
    · cases h with
      | tail _ h =>
        obtain ⟨m, s, e, hm⟩ := lsA_mem h
        have e1 : K = m := congrArg Lab.i1 e
        rw [e1] at hm; exact Nat.lt_irrefl _ hm
    · obtain ⟨m, s, e, hm⟩ := lsA_mem h
      have e1 : K = m := congrArg Lab.i1 e
      rw [e1] at hm; exact Nat.lt_irrefl _ hm
theorem nd_slB (g : Nat) : ∀ n, ND (slB g n)
  | 0 => trivial
  | n+1 => ⟨fun h => by
      obtain ⟨r, e, hr⟩ := slB_mem h
      have e1 : n = r := congrArg Lab.i2 e
      rw [e1] at hr; exact Nat.lt_irrefl _ hr, nd_slB g n⟩
theorem nd_slC (g : Nat) : ∀ n, ND (slC g n)
  | 0 => trivial
  | n+1 => ⟨fun h => by
      obtain ⟨r, e, hr⟩ := slC_mem h
      have e1 : n = r := congrArg Lab.i2 e
      rw [e1] at hr; exact Nat.lt_irrefl _ hr, nd_slC g n⟩
theorem nd_lsB (cy : Nat → Cyc) : ∀ G, ND (lsB cy G)
  | 0 => trivial
  | G+1 => ND.app (nd_slB G _) (nd_lsB cy G) (fun x h h' => by
      obtain ⟨r, e, _⟩ := slB_mem h
      obtain ⟨g, r', e', hg, _⟩ := lsB_mem h'
      have e1 : G = g := congrArg Lab.i1 (e.symm.trans e')
      rw [e1] at hg; exact Nat.lt_irrefl _ hg)
theorem nd_lsC (cy : Nat → Cyc) : ∀ G, ND (lsC cy G)
  | 0 => trivial
  | G+1 => ND.app (nd_slC G _) (nd_lsC cy G) (fun x h h' => by
      obtain ⟨r, e, _⟩ := slC_mem h
      obtain ⟨g, r', e', hg, _⟩ := lsC_mem h'
      have e1 : G = g := congrArg Lab.i1 (e.symm.trans e')
      rw [e1] at hg; exact Nat.lt_irrefl _ hg)

def Ty.nm : Ty → Nat
  | .O => 0
  | .A => 1
  | .B => 2
  | .C => 3
theorem ty_ne {x y : Lab} (h : x.ty.nm ≠ y.ty.nm) : x ≠ y := fun e => h (by rw [e])

theorem pts_nd (P : Prog) : ND (pts P) := by
  refine ⟨fun h => ?_, ND.app (nd_lsA _) (ND.app (nd_lsB _ _) (nd_lsC _ _) ?_) ?_⟩
  · cases mem_app h with
    | inl h => obtain ⟨m, s, e, _⟩ := lsA_mem h; exact ty_ne (x := .O) (y := .A m s) (by show 0 ≠ 1; decide) e
    | inr h => cases mem_app h with
      | inl h => obtain ⟨g, r, e, _⟩ := lsB_mem h; exact ty_ne (x := .O) (y := .B g r) (by show 0 ≠ 2; decide) e
      | inr h => obtain ⟨g, r, e, _⟩ := lsC_mem h; exact ty_ne (x := .O) (y := .C g r) (by show 0 ≠ 3; decide) e
  · intro x h h'
    obtain ⟨g, r, e, _⟩ := lsB_mem h
    obtain ⟨g', r', e', _⟩ := lsC_mem h'
    exact ty_ne (x := .B g r) (y := .C g' r') (by show 2 ≠ 3; decide) (e.symm.trans e')
  · intro x h h'
    obtain ⟨m, s, e, _⟩ := lsA_mem h
    cases mem_app h' with
    | inl h' =>
      obtain ⟨g', r', e', _⟩ := lsB_mem h'
      exact ty_ne (x := .A m s) (y := .B g' r') (by show 1 ≠ 2; decide) (e.symm.trans e')
    | inr h' =>
      obtain ⟨g', r', e', _⟩ := lsC_mem h'
      exact ty_ne (x := .A m s) (y := .C g' r') (by show 1 ≠ 3; decide) (e.symm.trans e')

theorem pts_ok {P : Prog} {x : Lab} (h : x ∈ pts P) : x.ok P := by
  have h' : x ∈ Lab.O :: (lsA P.K ++ (lsB P.cy P.G ++ lsC P.cy P.G)) := h
  cases h' with
  | head => exact trivial
  | tail _ h => cases mem_app h with
    | inl h => obtain ⟨m, s, e, hm⟩ := lsA_mem h; rw [e]; exact hm
    | inr h => cases mem_app h with
      | inl h => obtain ⟨g, r, e, hg⟩ := lsB_mem h; rw [e]; exact hg
      | inr h => obtain ⟨g, r, e, hg⟩ := lsC_mem h; rw [e]; exact hg
theorem ok_pts {P : Prog} : ∀ {x : Lab}, x.ok P → x ∈ pts P
  | .O, _ => List.Mem.head _
  | .A _ _, h => List.Mem.tail _ (mem_appL _ (mem_lsA h))
  | .B _ _, h => List.Mem.tail _ (mem_appR _ (mem_appL _ (mem_lsB h.1 h.2)))
  | .C _ _, h => List.Mem.tail _ (mem_appR _ (mem_appR _ (mem_lsC h.1 h.2)))

theorem pt_ok (P : Prog) (x : Fin (nP P)) : (pt P x.val).ok P := pts_ok (nthD_in _ x.isLt)
theorem pt_inj (P : Prog) {x y : Fin (nP P)} (h : pt P x.val = pt P y.val) : x = y :=
  Fin.eq_of_val_eq ((pts_nd P).inj _ x.isLt y.isLt h)
theorem pt_sur {P : Prog} {x : Lab} (h : x.ok P) : ∃ i : Fin (nP P), pt P i.val = x := by
  obtain ⟨i, hi, e⟩ := in_nthD .O (ok_pts h); exact ⟨⟨i, hi⟩, e⟩

def nbF (P : Prog) (x y z : Fin (nP P)) : Bool := nbL P (pt P x.val) (pt P y.val) (pt P z.val)

theorem rep_exact {K : Type} (F : DField K) {P : Prog} {κ : Lab → K} (H : Exact F.toCR P κ) (x y z : Fin (nP P)) :
    nbF P x y z = false ↔
      det3 F.toCR.op (vecL F.toCR κ (pt P x.val)) (vecL F.toCR κ (pt P y.val)) (vecL F.toCR κ (pt P z.val)) ≠ F.zero := by
  constructor
  · exact H.nonzero (pt_ok P x) (pt_ok P y) (pt_ok P z)
  · intro h
    cases hn : nbF P x y z with
    | false => rfl
    | true => exact absurd (H.zero (pt_ok P x) (pt_ok P y) (pt_ok P z) hn) h

theorem Weak.out {R : Type} {S : CR R} {P : Prog} {κ : Lab → R} (H : Weak S P κ) {x y z w : Lab}
    (hx : x.ok P) (hy : y.ok P) (hz : z.ok P) (hw : w.ok P) (h : nbL P x y z = false)
    (h0 : det3 S.op (vecL S κ x) (vecL S κ y) (vecL S κ z) = S.zero) (nx : w ≠ x) (ny : w ≠ y) (nz : w ≠ z) :
    det3 S.op (vecL S κ x) (vecL S κ y) (vecL S κ w) ≠ S.zero := by
  intro h1
  have c0 := (det_cls S H.one _ _ _ _ _ _).1 h0
  have c1 := (det_cls S H.one _ _ _ _ _ _).1 h1
  have ne : ∀ {u v : Lab}, u = v → eqL u v = false → False := fun e h => by
    rw [e, eqL_refl] at h; exact Bool.noConfusion h
  have cm : ∀ {a a' b c : R}, S.add a b = c → S.add a' b = c → a' = a := fun e e' => by
    rw [S.add_comm] at e e'; exact S.add_cancel (e'.trans e.symm)
  cases x <;> cases y <;> cases z <;>
    first
    | exact Bool.noConfusion h
    | exact c0
    | exact ne (H.inj _ _ hx hy trivial c0) h
    | exact ne (H.inj _ _ hx hz trivial c0) h
    | exact ne (H.inj _ _ hy hz trivial c0) h
    | (cases w <;>
        first
        | exact c1
        | exact nx (H.inj _ _ hw hx trivial c1.symm)
        | exact ny (H.inj _ _ hw hy trivial c1.symm)
        | exact nz (H.inj _ _ hw hz trivial (c1.symm.trans c0))
        | exact nz (H.inj _ _ hw hz trivial (S.add_cancel (c1.trans c0.symm)))
        | exact nz (H.inj _ _ hw hz trivial (cm c0 c1)))

theorem relax_weak {P : Prog} {κ : Lab → Int} (H : Weak intCR P κ) :
    RelaxOK (fun x : Fin (nP P) => vecL intCR κ (pt P x.val)) (nbF P) where
  s12 _ _ _ := nb12 P _ _ _
  s23 _ _ _ := nb23 P _ _ _
  same _ _ := nb_same P _ _
  weak x y z h := H.zero (pt_ok P x) (pt_ok P y) (pt_ok P z) h
  hyp x y z w h h0 nx ny nz := H.out (pt_ok P x) (pt_ok P y) (pt_ok P z) (pt_ok P w) h h0
    (fun e => nx (pt_inj P e)) (fun e => ny (pt_inj P e)) (fun e => nz (pt_inj P e))

theorem ori_weak {P : Prog} {κ : Lab → Int} (H : Weak intCR P κ) (M : Mat3 (nP P))
    (hM : ∀ x y z, M.B x y z ↔ nbF P x y z = false) : Orientable M := by
  have R := relax_weak H
  exact ⟨chi (fun x : Fin (nP P) => vecL intCR κ (pt P x.val)) (nbF P),
    ⟨chi_vals R, chi12 R, chi23 R, fun x y z => Iff.trans (hM x y z) (chi_supp R x y z), chi_gp R⟩⟩

theorem sz_pos (c : Cyc) : 0 < c.sz := by cases c <;> exact Nat.succ_pos _

theorem simple_lab {P : Prog} (hK : 0 < P.K) (hG : 0 < P.G) {x y : Lab} (h : x ≠ y) :
    ∃ z, z.ok P ∧ nbL P x y z = false := by
  have ne : ∀ {u v : Lab}, u ≠ v → eqL u v = false := fun {u v} h => by
    cases hb : eqL u v with
    | false => rfl
    | true => exact absurd (eqL_eq hb) h
  have a0 : (Lab.A 0 true).ok P := hK
  have b0 : (Lab.B 0 0).ok P := ⟨hG, sz_pos _⟩
  cases x with
  | O => cases y with
    | O => exact absurd rfl h
    | A m s => exact ⟨_, b0, rfl⟩
    | B g r => exact ⟨_, a0, rfl⟩
    | C g r => exact ⟨_, a0, rfl⟩
  | A m s => cases y with
    | O => exact ⟨_, b0, rfl⟩
    | A m' s' => exact ⟨_, b0, ne h⟩
    | B g r => exact ⟨.O, trivial, rfl⟩
    | C g r => exact ⟨.O, trivial, rfl⟩
  | B g r => cases y with
    | O => exact ⟨_, a0, rfl⟩
    | A m s => exact ⟨.O, trivial, rfl⟩
    | B g' r' => exact ⟨_, a0, ne h⟩
    | C g r => exact ⟨.O, trivial, rfl⟩
  | C g r => cases y with
    | O => exact ⟨_, a0, rfl⟩
    | A m s => exact ⟨.O, trivial, rfl⟩
    | B g r => exact ⟨.O, trivial, rfl⟩
    | C g' r' => exact ⟨_, a0, ne h⟩

theorem simple_nb {P : Prog} (hK : 0 < P.K) (hG : 0 < P.G) {x y : Fin (nP P)} (h : x ≠ y) :
    ∃ z, nbF P x y z = false := by
  obtain ⟨z, hz, hn⟩ := simple_lab hK hG (fun e => h (pt_inj P e))
  obtain ⟨i, e⟩ := pt_sur hz
  exact ⟨i, by unfold nbF; rw [e]; exact hn⟩

end SignP
