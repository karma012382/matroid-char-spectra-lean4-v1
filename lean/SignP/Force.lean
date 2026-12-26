import SignP.Place
set_option genInjectivity false
set_option genCtorIdx false
namespace SignP
open LiftP DesignKit

section
variable {K : Type} (F : DField K)

theorem nfABC (xa sa yb tb xc sc rho : K) :
    det3 F.toCR.op ⟨xa, F.ofInt 0, F.mul xa sa⟩ ⟨F.ofInt 0, yb, F.mul yb tb⟩ ⟨xc, F.mul xc rho, F.mul xc sc⟩
      = F.mul (F.mul xa (F.mul yb xc)) (F.toCR.op.sub sc (F.add sa (F.mul rho tb))) :=
  ringR F.toCR (envR F.zero [xa, sa, yb, tb, xc, sc, rho])
    (det3 eop ⟨.v 0, .c 0, .mul (.v 0) (.v 1)⟩ ⟨.c 0, .v 2, .mul (.v 2) (.v 3)⟩ ⟨.v 4, .mul (.v 4) (.v 6), .mul (.v 4) (.v 5)⟩)
    (.mul (.mul (.v 0) (.mul (.v 2) (.v 4))) (eop.sub (.v 5) (.add (.v 1) (.mul (.v 6) (.v 3))))) (by decide +kernel)
theorem nfAAB (xa sa xb sb yb zb : K) :
    det3 F.toCR.op ⟨xa, F.ofInt 0, F.mul xa sa⟩ ⟨xb, F.ofInt 0, F.mul xb sb⟩ ⟨F.ofInt 0, yb, zb⟩
      = F.mul (F.mul xa (F.mul xb yb)) (F.toCR.op.sub sa sb) :=
  ringR F.toCR (envR F.zero [xa, sa, xb, sb, yb, zb])
    (det3 eop ⟨.v 0, .c 0, .mul (.v 0) (.v 1)⟩ ⟨.v 2, .c 0, .mul (.v 2) (.v 3)⟩ ⟨.c 0, .v 4, .v 5⟩)
    (.mul (.mul (.v 0) (.mul (.v 2) (.v 4))) (eop.sub (.v 1) (.v 3))) (by decide +kernel)
theorem nfBBA (ya sa yb sb xc zc : K) :
    det3 F.toCR.op ⟨F.ofInt 0, ya, F.mul ya sa⟩ ⟨F.ofInt 0, yb, F.mul yb sb⟩ ⟨xc, F.ofInt 0, zc⟩
      = F.mul (F.mul ya (F.mul yb xc)) (F.toCR.op.sub sb sa) :=
  ringR F.toCR (envR F.zero [ya, sa, yb, sb, xc, zc])
    (det3 eop ⟨.c 0, .v 0, .mul (.v 0) (.v 1)⟩ ⟨.c 0, .v 2, .mul (.v 2) (.v 3)⟩ ⟨.v 4, .c 0, .v 5⟩)
    (.mul (.mul (.v 0) (.mul (.v 2) (.v 4))) (eop.sub (.v 3) (.v 1))) (by decide +kernel)
theorem nfCCA (xa sa xb sb xc sc rho : K) :
    det3 F.toCR.op ⟨xa, F.mul xa rho, F.mul xa sa⟩ ⟨xb, F.mul xb rho, F.mul xb sb⟩ ⟨xc, F.ofInt 0, F.mul xc sc⟩
      = F.mul (F.mul xa (F.mul xb xc)) (F.mul rho (F.toCR.op.sub sb sa)) :=
  ringR F.toCR (envR F.zero [xa, sa, xb, sb, xc, sc, rho])
    (det3 eop ⟨.v 0, .mul (.v 0) (.v 6), .mul (.v 0) (.v 1)⟩ ⟨.v 2, .mul (.v 2) (.v 6), .mul (.v 2) (.v 3)⟩ ⟨.v 4, .c 0, .mul (.v 4) (.v 5)⟩)
    (.mul (.mul (.v 0) (.mul (.v 2) (.v 4))) (.mul (.v 6) (eop.sub (.v 3) (.v 1)))) (by decide +kernel)

theorem adj_co (a b o u : V3 K) :
    mulMV F.toCR.op (adjM F.toCR.op (colM a b o)) u = ⟨det3 F.toCR.op u b o, det3 F.toCR.op a u o, det3 F.toCR.op a b u⟩ :=
  V3.ext'
    (ringR F.toCR (envR F.zero (flat2 [a, b, o, u] [])) (mulMV eop (adjM eop (colM (vE 0) (vE 1) (vE 2))) (vE 3)).x (det3 eop (vE 3) (vE 1) (vE 2)) (by decide +kernel))
    (ringR F.toCR (envR F.zero (flat2 [a, b, o, u] [])) (mulMV eop (adjM eop (colM (vE 0) (vE 1) (vE 2))) (vE 3)).y (det3 eop (vE 0) (vE 3) (vE 2)) (by decide +kernel))
    (ringR F.toCR (envR F.zero (flat2 [a, b, o, u] [])) (mulMV eop (adjM eop (colM (vE 0) (vE 1) (vE 2))) (vE 3)).z (det3 eop (vE 0) (vE 1) (vE 3)) (by decide +kernel))

theorem nfOCC (z x y x' y' s s' : K) :
    det3 F.toCR.op ⟨F.ofInt 0, F.ofInt 0, z⟩ ⟨x, y, s⟩ ⟨x', y', s'⟩ = F.mul z (F.toCR.op.sub (F.mul x y') (F.mul y x')) :=
  ringR F.toCR (envR F.zero [z, x, y, x', y', s, s']) (det3 eop ⟨.c 0, .c 0, .v 0⟩ ⟨.v 1, .v 2, .v 5⟩ ⟨.v 3, .v 4, .v 6⟩)
    (.mul (.v 0) (eop.sub (.mul (.v 1) (.v 4)) (.mul (.v 2) (.v 3)))) (by decide +kernel)

variable {F}

theorem mul_nz {a b : K} (ha : a ≠ F.zero) (hb : b ≠ F.zero) : F.mul a b ≠ F.zero := fun h =>
  (F.mul_eq_zero h).elim ha hb

theorem div_ex {x : K} (hx : x ≠ F.zero) (z : K) : ∃ t, z = F.mul x t := by
  obtain ⟨y, hy⟩ := F.inv x hx
  exact ⟨F.mul y z, by rw [← F.toCR.mul_assoc, hy, F.toCR.one_mul]⟩
theorem zero_of_mul {a b : K} (ha : a ≠ F.zero) (h : F.mul a b = F.zero) : b = F.zero :=
  (F.mul_eq_zero h).elim (fun h => absurd h ha) id

def LRep (F : DField K) (P : Prog) (W : Lab → V3 K) : Prop := ∀ x y z, x.ok P → y.ok P → z.ok P →
  (nbL P x y z = false ↔ det3 F.toCR.op (W x) (W y) (W z) ≠ F.zero)

theorem LRep.z {P : Prog} {W : Lab → V3 K} (h : LRep F P W) {x y z : Lab} (hx : x.ok P) (hy : y.ok P) (hz : z.ok P)
    (e : nbL P x y z = true) : det3 F.toCR.op (W x) (W y) (W z) = F.zero := by
  cases F.dec (det3 F.toCR.op (W x) (W y) (W z)) with
  | inl h' => exact h'
  | inr h' => rw [(h x y z hx hy hz).2 h'] at e; exact Bool.noConfusion e

def fnd : List Lab → Lab → Nat
  | [], _ => 0
  | y :: l, x => bif eqL y x then 0 else fnd l x + 1
theorem fnd_spec {x : Lab} : ∀ {l : List Lab}, x ∈ l → fnd l x < l.length ∧ nthD .O l (fnd l x) = x
  | y :: l, h => by
    show (bif eqL y x then 0 else fnd l x + 1) < l.length + 1 ∧ nthD .O (y :: l) (bif eqL y x then 0 else fnd l x + 1) = x
    cases hb : eqL y x with
    | true => exact ⟨Nat.succ_pos _, eqL_eq hb⟩
    | false =>
      have h' : x ∈ l := by
        cases h with
        | head => rw [eqL_refl] at hb; exact Bool.noConfusion hb
        | tail _ h => exact h
      exact ⟨Nat.succ_lt_succ (fnd_spec h').1, (fnd_spec h').2⟩

theorem lrep_of {P : Prog} {V : Fin (nP P) → V3 K}
    (h : ∀ x y z, nbF P x y z = false ↔ det3 F.toCR.op (V x) (V y) (V z) ≠ F.zero) : ∃ W, LRep F P W := by
  refine ⟨fun x => exF ⟨F.zero, F.zero, F.zero⟩ V (fnd (pts P) x), fun x y z hx hy hz => ?_⟩
  have key : ∀ {x : Lab}, x.ok P → ∃ i : Fin (nP P), pt P i.val = x ∧ fnd (pts P) x = i.val := fun hx =>
    ⟨⟨_, (fnd_spec (ok_pts hx)).1⟩, (fnd_spec (ok_pts hx)).2, rfl⟩
  obtain ⟨i, ei, fi⟩ := key hx
  obtain ⟨j, ej, fj⟩ := key hy
  obtain ⟨k, ek, fk⟩ := key hz
  show _ ↔ det3 F.toCR.op (exF _ V (fnd (pts P) x)) (exF _ V (fnd (pts P) y)) (exF _ V (fnd (pts P) z)) ≠ F.zero
  rw [fi, fj, fk, exF_eq, exF_eq, exF_eq, ← ei, ← ej, ← ek]
  exact h i j k

def Co (F : DField K) (rho : K) : Lab → V3 K → K → Prop
  | .O, _, _ => True
  | .A _ _, u, k => u.z = F.mul u.x k
  | .B _ _, u, k => ∃ t, u.z = F.mul u.y t ∧ k = F.mul rho t
  | .C _ _, u, k => u.z = F.mul u.x k

theorem normal_form {P : Prog} (HI : P.Idx) (hG : 0 < P.G) {W : Lab → V3 K} (hW : LRep F P W) :
    ∃ κ, Exact F.toCR P κ := by
  have a0 : (Lab.A 0 true).ok P := HI.1
  have b0 : (Lab.B 0 0).ok P := ⟨hG, sz_pos _⟩
  have o0 : Lab.O.ok P := trivial
  have c0 : (Lab.C 0 0).ok P := ⟨hG, sz_pos _⟩
  let M := adjM F.toCR.op (colM (W (.A 0 true)) (W (.B 0 0)) (W .O))
  have hD : det3 F.toCR.op (W (.A 0 true)) (W (.B 0 0)) (W .O) ≠ F.zero := (hW _ _ _ a0 b0 o0).1 rfl
  have hM : detM F.toCR.op M ≠ F.zero := by
    show detM F.toCR.op (adjM F.toCR.op _) ≠ _
    rw [det_adj, det_colM]; exact mul_nz hD hD

  obtain ⟨U, eU⟩ : ∃ U : Lab → V3 K, ∀ x, U x = mulMV F.toCR.op M (W x) := ⟨_, fun _ => rfl⟩
  have hU : LRep F P U := fun x y z hx hy hz => by
    rw [eU, eU, eU, det_mul]
    refine Iff.trans (hW x y z hx hy hz) ⟨fun h => mul_nz hM h, fun h h' => h ?_⟩
    rw [h']; exact F.toCR.mul_zero _
  have cx : ∀ x, (U x).x = det3 F.toCR.op (W x) (W (.B 0 0)) (W .O) := fun x => by rw [eU]; exact congrArg V3.x (adj_co F _ _ _ _)
  have cy : ∀ x, (U x).y = det3 F.toCR.op (W (.A 0 true)) (W x) (W .O) := fun x => by rw [eU]; exact congrArg V3.y (adj_co F _ _ _ _)
  have cz : ∀ x, (U x).z = det3 F.toCR.op (W (.A 0 true)) (W (.B 0 0)) (W x) := fun x => by rw [eU]; exact congrArg V3.z (adj_co F _ _ _ _)
  have Ax : ∀ {m s}, (Lab.A m s).ok P → (U (.A m s)).x ≠ F.zero := fun h => by rw [cx]; exact (hW _ _ _ h b0 o0).1 rfl
  have Ay : ∀ {m s}, (Lab.A m s).ok P → (U (.A m s)).y = F.ofInt 0 := fun h => by rw [cy]; exact (hW.z a0 h o0 rfl).trans F.toCR.ofInt_zero.symm
  have Bx : ∀ {g r}, (Lab.B g r).ok P → (U (.B g r)).x = F.ofInt 0 := fun h => by rw [cx]; exact (hW.z h b0 o0 rfl).trans F.toCR.ofInt_zero.symm
  have By : ∀ {g r}, (Lab.B g r).ok P → (U (.B g r)).y ≠ F.zero := fun h => by rw [cy]; exact (hW _ _ _ a0 h o0).1 rfl
  have Cx : ∀ {g r}, (Lab.C g r).ok P → (U (.C g r)).x ≠ F.zero := fun h => by rw [cx]; exact (hW _ _ _ h b0 o0).1 rfl
  have Cy : ∀ {g r}, (Lab.C g r).ok P → (U (.C g r)).y ≠ F.zero := fun h => by rw [cy]; exact (hW _ _ _ a0 h o0).1 rfl
  have Oz : (U .O).z ≠ F.zero := by rw [cz]; exact hD
  have Ov : U .O = ⟨F.ofInt 0, F.ofInt 0, (U .O).z⟩ := V3.ext'
    (by rw [cx]; exact (hW.z o0 b0 o0 rfl).trans F.toCR.ofInt_zero.symm) (by rw [cy]; exact (hW.z a0 o0 o0 rfl).trans F.toCR.ofInt_zero.symm) rfl

  obtain ⟨rho, hr⟩ := div_ex (Cx c0) (U (.C 0 0)).y
  have rn : rho ≠ F.zero := fun e => Cy c0 (by rw [hr, e]; exact F.toCR.mul_zero _)
  have Cr : ∀ {g r}, (Lab.C g r).ok P → (U (.C g r)).y = F.mul (U (.C g r)).x rho := fun {g r} h => by
    have h1 := hU.z o0 c0 h rfl
    rw [Ov] at h1
    have h2 := zero_of_mul Oz ((nfOCC F (U .O).z _ _ _ _ _ _).symm.trans h1)
    have h3 := F.toCR.eq_of_sub h2
    rw [hr, F.toCR.mul_assoc] at h3
    have h4 := F.toCR.eq_of_sub (zero_of_mul (Cx c0) (show F.mul (U (.C 0 0)).x (F.toCR.op.sub (U (.C g r)).y (F.mul rho (U (.C g r)).x)) = F.zero from by
      show F.mul _ (F.add _ (F.neg _)) = _
      rw [F.toCR.mul_add, F.toCR.mul_neg, h3]; exact F.toCR.add_neg _))
    rw [h4]; exact F.toCR.mul_comm _ _

  have ex : ∀ i, i < nP P → ∃ k, Co F rho (pt P i) (U (pt P i)) k := fun i _ => by
    have hk := pt_ok' P i
    revert hk
    generalize pt P i = x
    intro hk
    cases x with
    | O => exact ⟨F.zero, trivial⟩
    | A m s => exact div_ex (Ax hk) _
    | B g r => obtain ⟨t, ht⟩ := div_ex (By hk) (U (.B g r)).z; exact ⟨_, t, ht, rfl⟩
    | C g r => exact div_ex (Cx hk) _
  obtain ⟨f, hf⟩ := fchoice F.zero _ ex
  have hκ : ∀ x, x.ok P → Co F rho x (U x) (f (fnd (pts P) x)) := fun x hx => by
    have h1 := hf _ (fnd_spec (ok_pts hx)).1
    unfold pt at h1
    rw [(fnd_spec (ok_pts hx)).2] at h1; exact h1
  generalize hk' : (fun x => f (fnd (pts P) x)) = κ
  have hκ : ∀ x, x.ok P → Co F rho x (U x) (κ x) := fun x hx => by rw [← hk']; exact hκ x hx
  have vA : ∀ {m s}, (Lab.A m s).ok P → U (.A m s) = ⟨(U (.A m s)).x, F.ofInt 0, F.mul (U (.A m s)).x (κ (.A m s))⟩ :=
    fun h => V3.ext' rfl (Ay h) (hκ _ h)
  have vC : ∀ {g r}, (Lab.C g r).ok P → U (.C g r) = ⟨(U (.C g r)).x, F.mul (U (.C g r)).x rho, F.mul (U (.C g r)).x (κ (.C g r))⟩ :=
    fun h => V3.ext' rfl (Cr h) (hκ _ h)
  have core : ∀ {m s g r g' r'}, (Lab.A m s).ok P → (Lab.B g r).ok P → (Lab.C g' r').ok P →
      (det3 F.toCR.op (U (.A m s)) (U (.B g r)) (U (.C g' r')) = F.zero ↔
        F.add (κ (.A m s)) (κ (.B g r)) = κ (.C g' r')) := fun {m s g r g' r'} ha hb hc => by
    obtain ⟨t, ht, ek⟩ := hκ _ hb
    have vB : U (.B g r) = ⟨F.ofInt 0, (U (.B g r)).y, F.mul (U (.B g r)).y t⟩ := V3.ext' (Bx hb) rfl ht
    have e : det3 F.toCR.op (U (.A m s)) (U (.B g r)) (U (.C g' r')) =
        F.mul (F.mul (U (.A m s)).x (F.mul (U (.B g r)).y (U (.C g' r')).x))
          (F.toCR.op.sub (κ (.C g' r')) (F.add (κ (.A m s)) (F.mul rho t))) := by
      rw [vA ha, vB, vC hc]; exact nfABC F _ _ _ _ _ _ _
    rw [e, ek]
    constructor
    · intro h; exact (F.toCR.eq_of_sub (zero_of_mul (mul_nz (Ax ha) (mul_nz (By hb) (Cx hc))) h)).symm
    · intro h
      rw [h, show F.toCR.op.sub (κ (.C g' r')) (κ (.C g' r')) = F.zero from F.toCR.add_neg _]; exact F.toCR.mul_zero _
  have eqz : ∀ {x y z : Lab}, x.ok P → y.ok P → z.ok P → det3 F.toCR.op (U x) (U y) (U z) = F.zero → nbL P x y z = true :=
    fun {x y z} hx hy hz e => by
      cases hb : nbL P x y z with
      | true => rfl
      | false => exact absurd e ((hU x y z hx hy hz).1 hb)
  have sz : ∀ {a b : K}, a = b → F.toCR.op.sub a b = F.zero := fun h => by rw [h]; exact F.toCR.add_neg _
  refine ⟨κ, ⟨⟨F.one_ne, ?_, ?_⟩, ?_⟩⟩
  · intro x y hx hy hl he
    cases x with
    | O => exact hl.elim
    | A m s => cases y with
      | O => exact hl.elim
      | B _ _ => exact hl.elim
      | C _ _ => exact hl.elim
      | A m' s' =>
        refine eqL_eq (eqz hx hy b0 ?_)
        have vB : U (.B 0 0) = ⟨F.ofInt 0, (U (.B 0 0)).y, (U (.B 0 0)).z⟩ := V3.ext' (Bx b0) rfl rfl
        rw [vA hx, vA hy, vB, nfAAB, sz he]; exact F.toCR.mul_zero _
    | B g r => cases y with
      | O => exact hl.elim
      | A _ _ => exact hl.elim
      | C _ _ => exact hl.elim
      | B g' r' =>
        refine eqL_eq (eqz hx hy a0 ?_)
        obtain ⟨t, ht, ek⟩ := hκ _ hx
        obtain ⟨t', ht', ek'⟩ := hκ _ hy
        have vB : U (.B g r) = ⟨F.ofInt 0, (U (.B g r)).y, F.mul (U (.B g r)).y t⟩ := V3.ext' (Bx hx) rfl ht
        have vB' : U (.B g' r') = ⟨F.ofInt 0, (U (.B g' r')).y, F.mul (U (.B g' r')).y t'⟩ := V3.ext' (Bx hy) rfl ht'
        have vA0 : U (.A 0 true) = ⟨(U (.A 0 true)).x, F.ofInt 0, (U (.A 0 true)).z⟩ := V3.ext' rfl (Ay a0) rfl
        have et : t' = t := by
          rw [ek, ek'] at he
          refine F.toCR.eq_of_sub (zero_of_mul rn ?_)
          show F.mul _ (F.add _ (F.neg _)) = _
          rw [F.toCR.mul_add, F.toCR.mul_neg, he]; exact F.toCR.add_neg _
        rw [vB, vB', vA0, nfBBA, sz et]; exact F.toCR.mul_zero _
    | C g r => cases y with
      | O => exact hl.elim
      | A _ _ => exact hl.elim
      | B _ _ => exact hl.elim
      | C g' r' =>
        refine eqL_eq (eqz hx hy a0 ?_)
        rw [vC hx, vC hy, vA a0, nfCCA, sz he.symm, F.toCR.mul_zero]; exact F.toCR.mul_zero _
  · intro m s g r g' r' ha hb hc hi
    exact (core ha hb hc).1 (hU.z ha hb hc hi)
  · intro m s g r g' r' ha hb hc hi h
    exact (hU _ _ _ ha hb hc).1 hi ((core ha hb hc).2 h)

end

section
variable {R : Type} {S : CR R} {P : Prog} {κ : Lab → R}

def gap (S : CR R) (κ : Lab → R) (m : Nat) : R := S.op.sub (κ (.A m true)) (κ (.A m false))

theorem mv {a b c : R} (h : S.add a b = c) : a = S.op.sub c b := by
  rw [← h]
  show a = S.add (S.add a b) (S.neg b)
  rw [S.add_assoc, S.add_neg, S.add_zero]

theorem rel_four (H : Weak S P κ) (HI : P.Idx) {g i j k : Nat} (hg : g < P.G) (e : P.cy g = .four i j k) :
    S.add (gap S κ i) (gap S κ j) = S.add (gap S κ k) (gap S κ 0) := by
  have hi := HI.2 g hg
  rw [e] at hi
  obtain ⟨⟨iK, jK, kK⟩, _⟩ := hi
  have c : ∀ r r' m s, r < 4 → r' < 4 → m < P.K → incC (.four i j k) r r' m s = true →
      κ (.A m s) = S.op.sub (κ (.C g r')) (κ (.B g r)) := fun r r' m s hr hr' hm h =>
    mv (H.col m s g r g r' hm ⟨hg, by rw [e]; exact hr⟩ ⟨hg, by rw [e]; exact hr'⟩ (by
      show (Nat.beq g g && incC (P.cy g) r r' m s) = true
      rw [e, beq_refl', h]; rfl))
  have t : ∀ a, (Nat.beq a a && true) = true := fun a => by rw [beq_refl']; rfl
  unfold gap
  rw [c 0 0 i true (by decide) (by decide) iK (t i), c 3 2 i false (by decide) (by decide) iK (t i),
    c 1 1 j true (by decide) (by decide) jK (t j), c 0 3 j false (by decide) (by decide) jK (t j),
    c 1 0 k true (by decide) (by decide) kK (t k), c 2 2 k false (by decide) (by decide) kK (t k),
    c 2 1 0 true (by decide) (by decide) HI.1 rfl, c 3 3 0 false (by decide) (by decide) HI.1 rfl]
  exact ringR S (envR S.zero [κ (.B g 0), κ (.B g 1), κ (.B g 2), κ (.B g 3), κ (.C g 0), κ (.C g 1), κ (.C g 2), κ (.C g 3)])
    (.add (eop.sub (eop.sub (.v 4) (.v 0)) (eop.sub (.v 6) (.v 3))) (eop.sub (eop.sub (.v 5) (.v 1)) (eop.sub (.v 7) (.v 0))))
    (.add (eop.sub (eop.sub (.v 4) (.v 1)) (eop.sub (.v 6) (.v 2))) (eop.sub (eop.sub (.v 5) (.v 2)) (eop.sub (.v 7) (.v 3))))
    (by decide +kernel)

theorem rel_two (H : Weak S P κ) (HI : P.Idx) {g i k : Nat} (hg : g < P.G) (e : P.cy g = .two i k) :
    gap S κ i = gap S κ k := by
  have hi := HI.2 g hg
  rw [e] at hi
  obtain ⟨⟨iK, kK⟩, _⟩ := hi
  have c : ∀ r r' m s, r < 2 → r' < 2 → m < P.K → incC (.two i k) r r' m s = true →
      κ (.A m s) = S.op.sub (κ (.C g r')) (κ (.B g r)) := fun r r' m s hr hr' hm h =>
    mv (H.col m s g r g r' hm ⟨hg, by rw [e]; exact hr⟩ ⟨hg, by rw [e]; exact hr'⟩ (by
      show (Nat.beq g g && incC (P.cy g) r r' m s) = true
      rw [e, beq_refl', h]; rfl))
  have t : ∀ a, (Nat.beq a a && true) = true := fun a => by rw [beq_refl']; rfl
  unfold gap
  rw [c 0 0 i true (by decide) (by decide) iK (t i), c 0 1 i false (by decide) (by decide) iK (t i),
    c 1 0 k true (by decide) (by decide) kK (t k), c 1 1 k false (by decide) (by decide) kK (t k)]
  exact ringR S (envR S.zero [κ (.B g 0), κ (.B g 1), κ (.C g 0), κ (.C g 1)])
    (eop.sub (eop.sub (.v 2) (.v 0)) (eop.sub (.v 3) (.v 0))) (eop.sub (eop.sub (.v 2) (.v 1)) (eop.sub (.v 3) (.v 1)))
    (by decide +kernel)

theorem rel_mis (H : Exact S P κ) (HI : P.Idx) {g i k : Nat} (hg : g < P.G) (e : P.cy g = .mis i k) :
    gap S κ i ≠ gap S κ k := by
  have hi := HI.2 g hg
  rw [e] at hi
  obtain ⟨⟨iK, kK⟩, _⟩ := hi
  have c : ∀ r r' m s, r < 2 → r' < 2 → m < P.K → incC (.mis i k) r r' m s = true →
      κ (.A m s) = S.op.sub (κ (.C g r')) (κ (.B g r)) := fun r r' m s hr hr' hm h =>
    mv (H.col m s g r g r' hm ⟨hg, by rw [e]; exact hr⟩ ⟨hg, by rw [e]; exact hr'⟩ (by
      show (Nat.beq g g && incC (P.cy g) r r' m s) = true
      rw [e, beq_refl', h]; rfl))
  have t : ∀ a, (Nat.beq a a && true) = true := fun a => by rw [beq_refl']; rfl
  intro h
  refine H.non i false g 0 g 1 iK ⟨hg, by rw [e]; exact Nat.succ_pos 1⟩ ⟨hg, by rw [e]; exact Nat.lt_succ_self 1⟩ (by
    show (Nat.beq g g && incC (P.cy g) 0 1 i false) = false
    rw [e, beq_refl']; rfl) ?_
  unfold gap at h
  rw [c 0 0 i true (by decide) (by decide) iK (t i), c 1 0 k true (by decide) (by decide) kK (t k),
    c 1 1 k false (by decide) (by decide) kK (t k)] at h

  have h2 := sub_self' h
  refine S.eq_of_sub (Eq.trans ?_ h2)
  exact ringR S (envR S.zero [κ (.B g 0), κ (.B g 1), κ (.C g 0), κ (.C g 1), κ (.A i false)])
    (eop.sub (.add (.v 4) (.v 0)) (.v 3))
    (eop.sub (eop.sub (eop.sub (.v 2) (.v 1)) (eop.sub (.v 3) (.v 1))) (eop.sub (eop.sub (.v 2) (.v 0)) (.v 4)))
    (by decide +kernel)
where
  sub_self' {a b : R} (h : a = b) : S.op.sub b a = S.zero := by rw [h]; exact S.add_neg _

end
end SignP
