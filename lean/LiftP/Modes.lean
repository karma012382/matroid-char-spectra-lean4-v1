import LiftP.Bridge
set_option genInjectivity false
set_option genCtorIdx false
namespace LiftP
open DesignKit

def uPols : List UnitF → List Pol
  | [] => []
  | x :: l => x.u :: uPols l

def allColT (C : Cfg) : List (Nat × Nat × Nat) → Bool
  | [] => true
  | t :: l => colT C t.1 t.2.1 t.2.2 && allColT C l

def detsT (ch : Chart) : List (Nat × Nat × Nat) → List Pol
  | [] => []
  | t :: l => detT ch t.1 t.2.1 t.2.2 :: detsT ch l

def flat : List (List Nat) → List Nat
  | [] => []
  | l :: L => l ++ flat L

def allQ (g : Nat → Bool) : List Nat → Bool
  | [] => true
  | q :: l => g q && allQ g l

theorem allQ_spec {g : Nat → Bool} : ∀ {l : List Nat}, allQ g l = true → ∀ q, memN q l = true → g q = true
  | [], _, _, hq => absurd hq false_ne_true'
  | x :: l, h, q, hq => by
    have h1 := andT h
    cases memN_cons hq with
    | inl e => rw [e]; exact h1.1
    | inr hq' => exact allQ_spec h1.2 q hq'

theorem memN_app_false {p : Nat} : ∀ {l1 l2 : List Nat}, memN p (l1 ++ l2) = false →
    memN p l1 = false ∧ memN p l2 = false
  | [], l2, h => ⟨rfl, h⟩
  | x :: l1, l2, h => by
    have h' : (Nat.beq p x || memN p (l1 ++ l2)) = false := h
    cases hx : Nat.beq p x with
    | true => rw [hx] at h'; exact absurd h' (fun e => Bool.noConfusion e)
    | false =>
      rw [hx] at h'
      have h'' : memN p (l1 ++ l2) = false := h'
      have r := memN_app_false (l1 := l1) (l2 := l2) h''
      refine ⟨?_, r.2⟩
      show (Nat.beq p x || memN p l1) = false
      rw [hx]; exact r.1

theorem memN_true_of {p : Nat} {l : List Nat} (h : (!memN p l) = false) : memN p l = true := by
  cases hm : memN p l with
  | true => rfl
  | false => rw [hm] at h; exact absurd h (fun e => Bool.noConfusion e)

def allLt7 (l : List Nat) : Bool := allQ (fun q => Nat.blt q 7) l

theorem lt7_not_mem {p : Nat} (h7 : 7 ≤ p) {l : List Nat} (h : allLt7 l = true) : memN p l = false := by
  cases hm : memN p l with
  | false => rfl
  | true =>
    have := bltT (allQ_spec h p hm)
    exact absurd (Nat.lt_of_lt_of_le this h7) (Nat.lt_irrefl p)

section
variable {R : Type} {S : CR R} (W : Res S)

theorem uPols_unit {C : Cfg} {ch : Chart} {e : Env R} (hc : ChartOK W C ch e) :
    ∀ {l : List UnitF}, unitsOK C ch l = true → ∀ y, y ∈ uPols l → ¬ W.Z (evP S e y)
  | [], _, _, hy => nomatch hy
  | x :: l, h, y, hy => by
    have h1 := andT h
    cases hy with
    | head => exact unitF_unit W hc h1.1
    | tail _ hy' => exact uPols_unit hc h1.2 y hy'

theorem detsT_Z {C : Cfg} {ch : Chart} {e : Env R} (hc : ChartOK W C ch e) :
    ∀ {l : List (Nat × Nat × Nat)}, allColT C l = true → ∀ x, x ∈ detsT ch l → W.Z (evP S e x)
  | [], _, _, hx => nomatch hx
  | t :: l, h, x, hx => by
    have h1 := andT h
    cases hx with
    | head => exact hc.col _ _ _ h1.1
    | tail _ hx' => exact detsT_Z hc h1.2 x hx'

end

def goalsB (E : List Pol) : List (Nat × Pol) → Bool
  | [] => true
  | g :: l => eqB (nthD [] E g.1) g.2 && goalsB E l

def derB (us : List Pol) (gs : List (Nat × Pol)) : List Pol → List Op1 → Bool
  | E, [] => goalsB E gs
  | E, .lin ts :: rest => derB us gs (E ++ [sumLin E ts]) rest
  | E, .dvs i c us' g :: rest =>
      eqB (nthD [] E i) (mulP (cst c) (mulP (prodU us us') g)) && (idxOK us.length us' && derB us gs (E ++ [g]) rest)

section
variable {R : Type} {S : CR R} (W : Res S) (e : Env R)

theorem goalsB_sound {E : List Pol} (hE : AllZ W e E) :
    ∀ {gs : List (Nat × Pol)}, goalsB E gs = true → ∀ g, g ∈ gs → W.Z (evP S e g.2)
  | [], _, _, hg => nomatch hg
  | x :: l, h, g, hg => by
    have h1 := andT h
    cases hg with
    | head =>
      have hz := nthD_Z W e hE x.1
      rw [evP_eqB S e h1.1] at hz
      exact hz
    | tail _ hg' => exact goalsB_sound hE h1.2 g hg'

theorem derB_sound {us : List Pol} {gs : List (Nat × Pol)} (hus : ∀ x, x ∈ us → ¬ W.Z (evP S e x)) :
    ∀ (ops : List Op1) (E : List Pol), AllZ W e E → (∀ c, c ∈ pathCs ops → ¬ W.Z (S.ofInt c)) →
      derB us gs E ops = true → ∀ g, g ∈ gs → W.Z (evP S e g.2)
  | [], E, hE, _, h => goalsB_sound W e hE h
  | .lin ts :: rest, E, hE, hc, h =>
    derB_sound hus rest _ (AllZ.append W e hE (sumLin_Z W e hE ts)) hc h
  | .dvs i c us' g :: rest, E, hE, hc, h => by
    have h1 := andT h
    have h2 := andT h1.2
    have hz := nthD_Z W e hE i
    rw [evP_eqB S e h1.1, evP_mul, evP_mul, evP_cst] at hz
    have hcu : ¬ W.Z (S.ofInt c) := hc c (List.Mem.head _)
    have hg : W.Z (evP S e g) :=
      W.Z_cancel (prodU_unit W e hus us' h2.1) (W.Z_cancel hcu hz)
    exact derB_sound hus rest _ (AllZ.append W e hE hg)
      (fun c' hc' => hc c' (List.Mem.tail _ hc')) h2.2

end

def prodN : List Nat → Nat
  | [] => 1
  | q :: l => q * prodN l

noncomputable def allPrimeB : List Nat → Bool
  | [] => true
  | q :: l => primeB q && allPrimeB l

def absN : Int → Nat
  | .ofNat n => n
  | .negSucc n => n + 1

noncomputable def facB (c : Int) (fs : List Nat) : Bool := Nat.beq (absN c) (prodN fs) && allPrimeB fs

noncomputable def facAll : List Int → List (List Nat) → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | c :: cs, fs :: fss => facB c fs && facAll cs fss

theorem cg_absN {p : Nat} (hp : IsPrime p) : ∀ {c : Int}, Cg p c 0 → Cg p (absN c : Int) 0
  | .ofNat _, h => h
  | .negSucc _, h => (resP p hp).Zneg h

theorem prime_dvd_prod {p : Nat} (hp : IsPrime p) : ∀ {fs : List Nat}, allPrimeB fs = true →
    p ∣ prodN fs → memN p fs = true
  | [], _, h => absurd (Nat.le_trans hp.1 (le_of_dvd' (Nat.succ_pos 0) h)) (Nat.not_succ_le_self 1)
  | q :: l, ha, h => by
    have h1 := andT ha
    cases prime_dvd_mul hp h with
    | inl hq =>
      cases (primeB_spec h1.1).2 p hq with
      | inl e1 => rw [e1] at hp; exact absurd hp.1 (Nat.not_succ_le_self 1)
      | inr e2 =>
        show (Nat.beq p q || memN p l) = true
        rw [e2, beq_refl']; rfl
    | inr hl =>
      show (Nat.beq p q || memN p l) = true
      rw [prime_dvd_prod hp h1.2 hl]
      cases Nat.beq p q <;> rfl

theorem fac_ndvd {p : Nat} (hp : IsPrime p) {c : Int} {fs : List Nat} (h : facB c fs = true)
    (hm : memN p fs = false) : ¬ Cg p c 0 := by
  intro hc
  have h1 := andT h
  have hd := dvd_of_cg (cg_absN hp hc)
  rw [Nat.eq_of_beq_eq_true h1.1] at hd
  rw [prime_dvd_prod hp h1.2 hd] at hm
  exact absurd hm (fun e => Bool.noConfusion e)

theorem facAll_ndvd {p : Nat} (hp : IsPrime p) : ∀ {cs : List Int} {fss : List (List Nat)},
    facAll cs fss = true → memN p (flat fss) = false → ∀ c, c ∈ cs → ¬ Cg p c 0
  | [], [], _, _, _, hc => nomatch hc
  | [], _ :: _, h, _, _, _ => absurd h false_ne_true'
  | _ :: _, [], h, _, _, _ => absurd h false_ne_true'
  | d :: cs, fs :: fss, h, hm, c, hc => by
    have h1 := andT h
    have hm' := memN_app_false (l1 := fs) (l2 := flat fss) hm
    cases hc with
    | head => exact fac_ndvd hp h1.1 hm'.1
    | tail _ hc' => exact facAll_ndvd hp h1.2 hm'.2 c hc'

abbrev Alt := List Op1 × List (List Nat)

def badL (a : Alt) : List Nat := flat a.2

def allHave (q : Nat) : List Alt → Bool
  | [] => true
  | a :: l => memN q (badL a) && allHave q l

def altSafe (X : List Nat) : List Alt → Bool
  | [] => false
  | a :: l => allQ (fun q => !allHave q (a :: l) || (memN q X || Nat.blt q 7)) (badL a)

def goodAt (p : Nat) : List Alt → Bool
  | [] => false
  | a :: l => !memN p (badL a) || goodAt p l

theorem have_or_good (p : Nat) : ∀ (l : List Alt), allHave p l = true ∨ ∃ a, a ∈ l ∧ memN p (badL a) = false
  | [] => Or.inl rfl
  | a :: l => by
    cases hm : memN p (badL a) with
    | false => exact Or.inr ⟨a, List.Mem.head _, hm⟩
    | true =>
      cases have_or_good p l with
      | inl h =>
        refine Or.inl ?_
        show (memN p (badL a) && allHave p l) = true
        rw [hm, h]; rfl
      | inr h =>
        obtain ⟨b, hb, hb'⟩ := h
        exact Or.inr ⟨b, List.Mem.tail _ hb, hb'⟩

theorem pick_alt {X : List Nat} {alts : List Alt} (hs : altSafe X alts = true) {p : Nat} (h7 : 7 ≤ p)
    (hX : memN p X = false) : ∃ a, a ∈ alts ∧ memN p (badL a) = false := by
  cases have_or_good p alts with
  | inr h => exact h
  | inl h =>
    match alts, hs, h with
    | [], hs, _ => exact absurd hs false_ne_true'
    | a :: l, hs, h =>
      have ha : memN p (badL a) = true := (andT h).1
      have hg := allQ_spec hs p ha
      have hg' : (!allHave p (a :: l) || (memN p X || Nat.blt p 7)) = true := hg
      rw [h, hX] at hg'
      have hg'' : Nat.blt p 7 = true := hg'
      have := bltT hg''
      exact absurd (Nat.lt_of_lt_of_le this h7) (Nat.lt_irrefl p)

theorem goodAt_spec {p : Nat} : ∀ {alts : List Alt}, goodAt p alts = true → ∃ a, a ∈ alts ∧ memN p (badL a) = false
  | [], h => absurd h false_ne_true'
  | a :: l, h => by
    cases hm : memN p (badL a) with
    | false => exact ⟨a, List.Mem.head _, hm⟩
    | true =>
      have h' : (!memN p (badL a) || goodAt p l) = true := h
      rw [hm] at h'
      have h'' : goodAt p l = true := h'
      obtain ⟨b, hb, hb'⟩ := goodAt_spec h''
      exact ⟨b, List.Mem.tail _ hb, hb'⟩

def nsE (f : Pol) : List Pol := [f, dP 0 f, dP 1 f, dP 2 f]

noncomputable def altsOK (us : List Pol) (E : List Pol) : List Alt → Bool
  | [] => true
  | a :: l => checkPath us E a.1 && (facAll (pathCs a.1) a.2 && altsOK us E l)

theorem altsOK_mem {us E : List Pol} : ∀ {l : List Alt}, altsOK us E l = true → ∀ a, a ∈ l →
    checkPath us E a.1 = true ∧ facAll (pathCs a.1) a.2 = true
  | [], _, _, ha => nomatch ha
  | b :: l, h, a, ha => by
    have h1 := andT h
    have h2 := andT h1.2
    cases ha with
    | head => exact ⟨h1.1, h2.1⟩
    | tail _ ha' => exact altsOK_mem h2.2 a ha'

def NS {R : Type} {S : CR R} (W : Res S) (C : Cfg) (ch : Chart) (f : Pol) : Prop :=
  ∀ e, ChartOK W C ch e → W.Z (evP S e f) → ∃ r, ¬ W.Z (evP S e (dP r f))

theorem ns_of_path {R : Type} {S : CR R} (W : Res S) {C : Cfg} {ch : Chart} {us : List UnitF} {f : Pol}
    (hu : unitsOK C ch us = true) {ops : List Op1} (hck : checkPath (uPols us) (nsE f) ops = true)
    (hc : ∀ c, c ∈ pathCs ops → ¬ W.Z (S.ofInt c)) : NS W C ch f := by
  intro e he hf
  have hus := uPols_unit W he hu
  cases W.Zem (evP S e (dP 0 f)) with
  | inr h0 => exact ⟨0, h0⟩
  | inl z0 =>
    cases W.Zem (evP S e (dP 1 f)) with
    | inr h1 => exact ⟨1, h1⟩
    | inl z1 =>
      cases W.Zem (evP S e (dP 2 f)) with
      | inr h2 => exact ⟨2, h2⟩
      | inl z2 =>
        have hall : AllZ W e (nsE f) := by
          intro x hx
          cases hx with
          | head => exact hf
          | tail _ hx => cases hx with
            | head => exact z0
            | tail _ hx => cases hx with
              | head => exact z1
              | tail _ hx => cases hx with
                | head => exact z2
                | tail _ hx => exact nomatch hx
        exact False.elim (checkPath_sound W e hus ops (nsE f) hall hc hck)

theorem ns_of_alts {p : Nat} (hp : IsPrime p) {C : Cfg} {ch : Chart} {us : List UnitF} {f : Pol}
    (hu : unitsOK C ch us = true) {alts : List Alt} (hok : altsOK (uPols us) (nsE f) alts = true)
    (hg : ∃ a, a ∈ alts ∧ memN p (badL a) = false) : NS (resP p hp) C ch f := by
  obtain ⟨a, ha, hm⟩ := hg
  have h := altsOK_mem hok a ha
  exact ns_of_path (resP p hp) hu h.1 (fun c hc => facAll_ndvd hp h.2 hm c hc)

def lookQ : List (Nat × Nat × Nat × Pol × Pol) → Nat → Nat → Nat → Pol × Pol
  | [], _, _, _ => ([], [])
  | x :: l, i, j, k => match Nat.beq x.1 i && (Nat.beq x.2.1 j && Nat.beq x.2.2.1 k) with
    | true => x.2.2.2
    | false => lookQ l i j k

def divChk (D g0 f : Pol) (ah : Pol × Pol) : Bool := eqB D (addP (mulP g0 ah.1) (mulP f ah.2))

def colDivB (C : Cfg) (ch : Chart) (g0 f : Pol) (qs : List (Nat × Nat × Nat × Pol × Pol)) : Bool :=
  allTri C.n (fun i j k => !colB C.lines i j k || divChk (detT ch i j k) g0 f (lookQ qs i j k))

theorem divChk_sound {D g0 f : Pol} {ah : Pol × Pol} (h : divChk D g0 f ah = true) {N : Nat} {e : Env Int}
    (hf : Cg N (evP intCR e f) 0) (hg : evP intCR e g0 = intCR.zero) : Cg N (evP intCR e D) 0 := by
  have h1 := evP_eqB intCR e h
  rw [h1, evP_add, evP_mul, evP_mul, hg, intCR.zero_mul, intCR.zero_add]
  have : Cg N (evP intCR e ah.2 * evP intCR e f) 0 := cg_zero_mul _ hf
  rw [zmul_comm] at this
  exact this

theorem colDiv_sound {C : Cfg} {ch : Chart} {g0 f : Pol} {qs : List (Nat × Nat × Nat × Pol × Pol)}
    (h : colDivB C ch g0 f qs = true) {N : Nat} {e : Env Int}
    (hf : Cg N (evP intCR e f) 0) (hg : evP intCR e g0 = intCR.zero) :
    ∀ i j k, i < j → j < k → k < C.n → colB C.lines i j k = true → Cg N (evP intCR e (detT ch i j k)) 0 := by
  intro i j k hij hjk hk hc
  have h1 : (!colB C.lines i j k || divChk (detT ch i j k) g0 f (lookQ qs i j k)) = true :=
    allTri_spec h i j k hij hjk hk
  rw [hc] at h1
  have h2 : divChk (detT ch i j k) g0 f (lookQ qs i j k) = true := h1
  exact divChk_sound h2 hf hg

def Env.set {R : Type} (e : Env R) : Nat → R → Env R
  | 0, v => ⟨v, e.y, e.z⟩
  | 1, v => ⟨e.x, v, e.z⟩
  | _+2, v => ⟨e.x, e.y, v⟩

def expZ : Nat → Mo → Bool
  | 0, m => Nat.beq m.a 0
  | 1, m => Nat.beq m.b 0
  | _+2, m => Nat.beq m.c 0

def noVar (r : Nat) : Pol → Bool
  | [] => true
  | x :: p => expZ r x.1 && noVar r p

section
variable {R : Type} (S : CR R)

theorem evMo_set (e : Env R) (v : R) : ∀ (r : Nat) (m : Mo), expZ r m = true → evMo S (e.set r v) m = evMo S e m
  | 0, m, h => by
    have ha : m.a = 0 := Nat.eq_of_beq_eq_true h
    show S.mul (S.mul (pw S v m.a) (pw S e.y m.b)) (pw S e.z m.c)
      = S.mul (S.mul (pw S e.x m.a) (pw S e.y m.b)) (pw S e.z m.c)
    rw [ha]; rfl
  | 1, m, h => by
    have hb : m.b = 0 := Nat.eq_of_beq_eq_true h
    show S.mul (S.mul (pw S e.x m.a) (pw S v m.b)) (pw S e.z m.c)
      = S.mul (S.mul (pw S e.x m.a) (pw S e.y m.b)) (pw S e.z m.c)
    rw [hb]; rfl
  | _+2, m, h => by
    have hc : m.c = 0 := Nat.eq_of_beq_eq_true h
    show S.mul (S.mul (pw S e.x m.a) (pw S e.y m.b)) (pw S v m.c)
      = S.mul (S.mul (pw S e.x m.a) (pw S e.y m.b)) (pw S e.z m.c)
    rw [hc]; rfl

theorem evP_set (e : Env R) (v : R) (r : Nat) : ∀ (p : Pol), noVar r p = true → evP S (e.set r v) p = evP S e p
  | [], _ => rfl
  | x :: p, h => by
    have h1 := andT h
    show S.add (S.mul (S.ofInt x.2) (evMo S (e.set r v) x.1)) (evP S (e.set r v) p)
      = S.add (S.mul (S.ofInt x.2) (evMo S e x.1)) (evP S e p)
    rw [evMo_set S e v r x.1 h1.1, evP_set e v r p h1.2]

theorem get_set (e : Env R) (v : R) : ∀ r, (e.set r v).get r = v
  | 0 => rfl
  | 1 => rfl
  | _+2 => rfl

end

theorem CgE.get {N : Nat} {e e' : Env Int} (h : CgE N e e') : ∀ r, Cg N (e.get r) (e'.get r)
  | 0 => h.1
  | 1 => h.2.1
  | _+2 => h.2.2

theorem CgE_set {N : Nat} {e : Env Int} {v : Int} : ∀ {r : Nat}, Cg N v (e.get r) → CgE N (e.set r v) e
  | 0, h => ⟨h, Cg.refl N _, Cg.refl N _⟩
  | 1, h => ⟨Cg.refl N _, h, Cg.refl N _⟩
  | _+2, h => ⟨Cg.refl N _, Cg.refl N _, h⟩

structure ECert where
  ch : Chart
  us : List UnitF
  ts : List (Nat × Nat × Nat)
  ops : List Op1
  fss : List (List Nat)

noncomputable def ECert.ok (C : Cfg) (s : ECert) : Bool :=
  wfB C s.ch && (unitsOK C s.ch s.us && (allColT C s.ts && (checkPath (uPols s.us) (detsT s.ch s.ts) s.ops &&
    (facAll (pathCs s.ops) s.fss && csNZ (pathCs s.ops)))))

theorem ECert.noSRW {C : Cfg} {s : ECert} (hok : s.ok C = true) {R : Type} {S : CR R} (W : Res S)
    (hc : ∀ c, c ∈ pathCs s.ops → ¬ W.Z (S.ofInt c)) : ∀ P, ¬ SRW W C P := by
  intro P hP
  have h1 := andT hok
  have h2 := andT h1.2
  have h3 := andT h2.2
  have h4 := andT h3.2
  obtain ⟨M, e, _, hce, _⟩ := chartOK_of W C s.ch h1.1 P hP
  exact checkPath_sound W e (uPols_unit W hce h2.1) s.ops _ (detsT_Z W hce h3.1) hc h4.1

theorem ECert.empty0 {C : Cfg} {s : ECert} (hok : s.ok C = true) : Empty0 C := by
  intro K F h0 P hP
  have h5 := andT (andT (andT (andT (andT hok).2).2).2).2
  exact ECert.noSRW hok F.res (fun c hc => h0 c (csNZ_spec h5.2 c hc)) P (SRK.srw hP)

theorem ECert.noSRp {C : Cfg} {s : ECert} (hok : s.ok C = true) {p : Nat} (hp : IsPrime p)
    (hm : memN p (flat s.fss) = false) : ∀ P, ¬ SRp p C P := by
  intro P hP
  have h5 := andT (andT (andT (andT (andT hok).2).2).2).2
  exact ECert.noSRW hok (resP p hp) (fun c hc => facAll_ndvd hp h5.1 hm c hc) P (SRp.srw hp hP)

structure SCert where
  ch : Chart
  us : List UnitF
  ts : List (Nat × Nat × Nat)
  dops : List Op1
  dfs : List (List Nat)
  f : Pol
  fi : Nat
  sb : Bool
  sr : Nat
  ss : Pol
  si : Nat
  qs : List (Nat × Nat × Nat × Pol × Pol)
  alts : List Alt

def SCert.g0 (s : SCert) : Pol :=
  match s.sb with
  | true => subP (var s.sr) s.ss
  | false => []

def SCert.goals (s : SCert) : List (Nat × Pol) :=
  match s.sb with
  | true => [(s.fi, s.f), (s.si, subP (var s.sr) s.ss)]
  | false => [(s.fi, s.f)]

def SCert.subOK (s : SCert) : Bool :=
  match s.sb with
  | true => noVar s.sr s.f && noVar s.sr s.ss
  | false => true

noncomputable def SCert.ok (C : Cfg) (s : SCert) : Bool :=
  wfB C s.ch && (unitsOK C s.ch s.us && (allColT C s.ts &&
    (derB (uPols s.us) s.goals (detsT s.ch s.ts) s.dops && (facAll (pathCs s.dops) s.dfs &&
    (allLt7 (flat s.dfs) && (s.subOK && (colDivB C s.ch s.g0 s.f s.qs &&
    altsOK (uPols s.us) (nsE s.f) s.alts)))))))

structure SCert.OK (C : Cfg) (s : SCert) : Prop where
  wf : wfB C s.ch = true
  us : unitsOK C s.ch s.us = true
  ts : allColT C s.ts = true
  der : derB (uPols s.us) s.goals (detsT s.ch s.ts) s.dops = true
  dfs : facAll (pathCs s.dops) s.dfs = true
  lt7 : allLt7 (flat s.dfs) = true
  sub : s.subOK = true
  col : colDivB C s.ch s.g0 s.f s.qs = true
  alts : altsOK (uPols s.us) (nsE s.f) s.alts = true

theorem SCert.ok_spec {C : Cfg} {s : SCert} (h : s.ok C = true) : SCert.OK C s := by
  have h1 := andT h
  have h2 := andT h1.2
  have h3 := andT h2.2
  have h4 := andT h3.2
  have h5 := andT h4.2
  have h6 := andT h5.2
  have h7 := andT h6.2
  have h8 := andT h7.2
  exact ⟨h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h7.1, h8.1, h8.2⟩

theorem SCert.fgoal (s : SCert) : (s.fi, s.f) ∈ s.goals := by
  cases hb : s.sb with
  | true =>
    show (s.fi, s.f) ∈ (match s.sb with
      | true => [(s.fi, s.f), (s.si, subP (var s.sr) s.ss)]
      | false => [(s.fi, s.f)])
    rw [hb]; exact List.Mem.head _
  | false =>
    show (s.fi, s.f) ∈ (match s.sb with
      | true => [(s.fi, s.f), (s.si, subP (var s.sr) s.ss)]
      | false => [(s.fi, s.f)])
    rw [hb]; exact List.Mem.head _

theorem SCert.sgoal {s : SCert} (hb : s.sb = true) : (s.si, subP (var s.sr) s.ss) ∈ s.goals := by
  show (s.si, subP (var s.sr) s.ss) ∈ (match s.sb with
    | true => [(s.fi, s.f), (s.si, subP (var s.sr) s.ss)]
    | false => [(s.fi, s.f)])
  rw [hb]; exact List.Mem.tail _ (List.Mem.head _)

theorem SCert.g0_f {s : SCert} (hb : s.sb = false) : s.g0 = [] := by
  show (match s.sb with
    | true => subP (var s.sr) s.ss
    | false => []) = []
  rw [hb]

theorem SCert.g0_t {s : SCert} (hb : s.sb = true) : s.g0 = subP (var s.sr) s.ss := by
  show (match s.sb with
    | true => subP (var s.sr) s.ss
    | false => []) = subP (var s.sr) s.ss
  rw [hb]

theorem SCert.subOK_t {s : SCert} (hb : s.sb = true) (h : s.subOK = true) :
    noVar s.sr s.f = true ∧ noVar s.sr s.ss = true := by
  have h' : (match s.sb with
    | true => noVar s.sr s.f && noVar s.sr s.ss
    | false => true) = true := h
  rw [hb] at h'
  have h'' : (noVar s.sr s.f && noVar s.sr s.ss) = true := h'
  exact andT h''

theorem g0_set_zero (e : Env Int) {r : Nat} {s : Pol} (hs : noVar r s = true) :
    evP intCR (e.set r (evP intCR e s)) (subP (var r) s) = intCR.zero := by
  rw [evP_sub, evP_var, get_set, evP_set intCR e _ r s hs]
  exact intCR.sub_self _

theorem SCert.start {C : Cfg} {s : SCert} (hs : SCert.OK C s) {p : Nat} (hp : IsPrime p) (h7 : 7 ≤ p)
    {P : Nat → V3 Int} (hP : SRp p C P) :
    ∃ (M : M3 Int) (e : Env Int), ¬ (resP p hp).Z (detM intCR.op M) ∧ ChartOK (resP p hp) C s.ch e ∧
      (∀ i, i < C.n → (resP p hp).PEq (ptV intCR s.ch e i) (mulMV intCR.op M (P i))) ∧
      (∀ g, g ∈ s.goals → Cg p (evP intCR e g.2) 0) := by
  obtain ⟨M, e, hM, hc, hpe⟩ := chartOK_of (resP p hp) C s.ch hs.wf P (SRp.srw hp hP)
  refine ⟨M, e, hM, hc, hpe, ?_⟩
  exact derB_sound (resP p hp) e (uPols_unit (resP p hp) hc hs.us) s.dops _ (detsT_Z (resP p hp) hc hs.ts)
    (fun c hcc => facAll_ndvd hp hs.dfs (lt7_not_mem h7 hs.lt7) c hcc) hs.der

theorem SCert.lift {C : Cfg} {s : SCert} (hok : s.ok C = true) {p : Nat} (hp : IsPrime p) (h7 : 7 ≤ p)
    (hns : NS (resP p hp) C s.ch s.f) : ∀ P, SRp p C P → Lift2 p C P := by
  intro P hP
  have hs := SCert.ok_spec hok
  obtain ⟨M, e, hM, hc, hpe, hg⟩ := SCert.start hs hp h7 hP
  have hf : Cg p (evP intCR e s.f) 0 := hg _ s.fgoal
  obtain ⟨r, hr⟩ := hns e hc hf
  obtain ⟨inv, hinv⟩ := resP_inv hp _ hr
  have hd : Cg p (evP intCR e (dP r s.f) * inv) 1 := by
    obtain ⟨z, hz⟩ := hinv
    exact ⟨z, by rw [← hz, zsub0]⟩
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hp.1
  have h1 : Cg (p * p) (evP intCR (hstep s.f r inv p e) s.f) 0 :=
    hensel_step s.f r inv (N' := 1) hp0 (Nat.one_mul p).symm e hf hd
  have hcg1 : CgE p (hstep s.f r inv p e) e := CgE.sh p e r _
  cases hb : s.sb with
  | false =>
    refine lift_of_point hp hM hpe hcg1 ?_
    exact colDiv_sound hs.col h1 (by rw [SCert.g0_f hb]; rfl)
  | true =>
    have hsub := SCert.subOK_t hb hs.sub
    let e1 := hstep s.f r inv p e
    let e2 := e1.set s.sr (evP intCR e1 s.ss)
    have hz : Cg p (evP intCR e (subP (var s.sr) s.ss)) 0 := hg _ (SCert.sgoal hb)
    rw [evP_sub, evP_var] at hz
    have hcg2 : CgE p e2 e := by
      refine CgE.trans (CgE_set ?_) hcg1
      have c1 : Cg p (evP intCR e1 s.ss) (evP intCR e s.ss) := evP_cg hcg1 s.ss
      have c2 : Cg p (evP intCR e s.ss) (e.get s.sr) :=
        Cg.symm (cgW' hp (a := e.get s.sr) (b := evP intCR e s.ss) hz)
      have c3 : Cg p (e.get s.sr) (e1.get s.sr) := Cg.symm (CgE.get hcg1 s.sr)
      exact Cg.trans c1 (Cg.trans c2 c3)
    have hf2 : Cg (p * p) (evP intCR e2 s.f) 0 := by
      show Cg (p * p) (evP intCR (e1.set s.sr (evP intCR e1 s.ss)) s.f) 0
      rw [evP_set intCR e1 _ s.sr s.f hsub.1]; exact h1
    refine lift_of_point hp hM hpe hcg2 ?_
    exact colDiv_sound hs.col hf2 (by rw [SCert.g0_t hb]; exact g0_set_zero e1 hsub.2)

theorem SCert.lift_gen {C : Cfg} {s : SCert} (hok : s.ok C = true) {X : List Nat}
    (hsafe : altSafe X s.alts = true) {p : Nat} (hp : IsPrime p) (h7 : 7 ≤ p) (hX : memN p X = false) :
    ∀ P, SRp p C P → Lift2 p C P :=
  SCert.lift hok hp h7 (ns_of_alts hp (SCert.ok_spec hok).us (SCert.ok_spec hok).alts (pick_alt hsafe h7 hX))

theorem SCert.lift_at {C : Cfg} {s : SCert} (hok : s.ok C = true) {p : Nat} (hp : IsPrime p) (h7 : 7 ≤ p)
    (hg : goodAt p s.alts = true) : ∀ P, SRp p C P → Lift2 p C P :=
  SCert.lift hok hp h7 (ns_of_alts hp (SCert.ok_spec hok).us (SCert.ok_spec hok).alts (goodAt_spec hg))

def freeOK (C : Cfg) (ch : Chart) : Bool := wfB C ch && colDivB C ch [] [] []

theorem free_lift {C : Cfg} {ch : Chart} (hok : freeOK C ch = true) {p : Nat} (hp : IsPrime p) :
    ∀ P, SRp p C P → Lift2 p C P := by
  intro P hP
  have h1 := andT hok
  obtain ⟨M, e, hM, _, hpe⟩ := chartOK_of (resP p hp) C ch h1.1 P (SRp.srw hp hP)
  exact lift_of_point hp hM hpe (CgE.refl p e) (colDiv_sound h1.2 (Cg.refl _ _) rfl)

def anyK (g : Nat → Nat → Nat → Bool) (i j : Nat) : Nat → Bool
  | 0 => false
  | k+1 => (Nat.blt j k && g i j k) || anyK g i j k
def anyJ (g : Nat → Nat → Nat → Bool) (n i : Nat) : Nat → Bool
  | 0 => false
  | j+1 => (Nat.blt i j && anyK g i j n) || anyJ g n i j
def anyI (g : Nat → Nat → Nat → Bool) (n : Nat) : Nat → Bool
  | 0 => false
  | i+1 => anyJ g n i n || anyI g n i
def anyTri (n : Nat) (g : Nat → Nat → Nat → Bool) : Bool := anyI g n n

theorem anyK_spec {g : Nat → Nat → Nat → Bool} {i j : Nat} :
    ∀ {m}, anyK g i j m = true → ∃ k, j < k ∧ k < m ∧ g i j k = true
  | 0, h => absurd h (fun e => Bool.noConfusion e)
  | m+1, h => by
    cases orT h with
    | inl h' =>
      have h2 := andT h'
      exact ⟨m, bltT h2.1, Nat.lt_succ_self m, h2.2⟩
    | inr h' =>
      obtain ⟨k, a, b, c⟩ := anyK_spec h'
      exact ⟨k, a, Nat.lt_trans b (Nat.lt_succ_self m), c⟩

theorem anyJ_spec {g : Nat → Nat → Nat → Bool} {n i : Nat} :
    ∀ {m}, anyJ g n i m = true → ∃ j k, i < j ∧ j < k ∧ k < n ∧ g i j k = true
  | 0, h => absurd h (fun e => Bool.noConfusion e)
  | m+1, h => by
    cases orT h with
    | inl h' =>
      have h2 := andT h'
      obtain ⟨k, a, b, c⟩ := anyK_spec h2.2
      exact ⟨m, k, bltT h2.1, a, b, c⟩
    | inr h' => exact anyJ_spec h'

theorem anyI_spec {g : Nat → Nat → Nat → Bool} {n : Nat} :
    ∀ {m}, anyI g n m = true → ∃ i j k, i < j ∧ j < k ∧ k < n ∧ g i j k = true
  | 0, h => absurd h (fun e => Bool.noConfusion e)
  | m+1, h => by
    cases orT h with
    | inl h' =>
      obtain ⟨j, k, a, b, c, d⟩ := anyJ_spec h'
      exact ⟨m, j, k, a, b, c, d⟩
    | inr h' => exact anyI_spec h'

theorem anyTri_spec {n : Nat} {g : Nat → Nat → Nat → Bool} (h : anyTri n g = true) :
    ∃ i j k, i < j ∧ j < k ∧ k < n ∧ g i j k = true := anyI_spec h

def allN (g : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => g n && allN g n

theorem allN_spec {g : Nat → Bool} : ∀ {n}, allN g n = true → ∀ x, x < n → g x = true
  | 0, _, x, hx => absurd hx (Nat.not_lt_zero x)
  | n+1, h, x, hx => by
    have h1 := andT h
    cases lt_cases_succ hx with
    | inl hl => exact allN_spec h1.2 x hl
    | inr he => rw [he]; exact h1.1

def ptI (ch : Chart) (e : Env Int) (i : Nat) : V3 Int := ptV intCR ch e i

def boxPt (p : Nat) (C : Cfg) (ch : Chart) (f : Pol) (e : Env Int) : Bool :=
  !dvdB p (evP intCR e f) || (!dvdB p (evP intCR e (dP 0 f)) || (!dvdB p (evP intCR e (dP 1 f)) ||
    (!dvdB p (evP intCR e (dP 2 f)) ||
    anyTri C.n (fun i j k => nonT C i j k && dvdB p (det3Z (ptI ch e i) (ptI ch e j) (ptI ch e k))))))

def enumNS (p : Nat) (C : Cfg) (ch : Chart) (f : Pol) : Bool :=
  allN (fun a => allN (fun b => allN (fun c =>
    boxPt p C ch f ⟨(a : Int), (b : Int), (c : Int)⟩) p) p) p

theorem cgE_res {p : Nat} (hp0 : 0 < p) (e : Env Int) :
    CgE p e ⟨(resN p e.x : Int), (resN p e.y : Int), (resN p e.z : Int)⟩ :=
  ⟨(resN_spec hp0 e.x).1, (resN_spec hp0 e.y).1, (resN_spec hp0 e.z).1⟩

theorem ns_of_enum {p : Nat} (hp : IsPrime p) {C : Cfg} {ch : Chart} {f : Pol}
    (hok : enumNS p C ch f = true) : NS (resP p hp) C ch f := by
  intro e hc hf
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hp.1
  have hce := cgE_res hp0 e
  generalize he0 : (⟨(resN p e.x : Int), (resN p e.y : Int), (resN p e.z : Int)⟩ : Env Int) = e0 at hce
  have hbox : boxPt p C ch f e0 = true := by
    rw [← he0]
    exact allN_spec (allN_spec (allN_spec hok _ (resN_spec hp0 e.x).2) _ (resN_spec hp0 e.y).2) _
      (resN_spec hp0 e.z).2
  have zc : ∀ g : Pol, Cg p (evP intCR e g) 0 → dvdB p (evP intCR e0 g) = true := by
    intro g hg
    cases hb : dvdB p (evP intCR e0 g) with
    | true => rfl
    | false => exact absurd (Cg.trans (Cg.symm (evP_cg hce g)) hg) (dvdB_false hp0 hb)
  cases (resP p hp).Zem (evP intCR e (dP 0 f)) with
  | inr h0 => exact ⟨0, h0⟩
  | inl z0 =>
    cases (resP p hp).Zem (evP intCR e (dP 1 f)) with
    | inr h1 => exact ⟨1, h1⟩
    | inl z1 =>
      cases (resP p hp).Zem (evP intCR e (dP 2 f)) with
      | inr h2 => exact ⟨2, h2⟩
      | inl z2 =>
        have hb : (!dvdB p (evP intCR e0 f) || (!dvdB p (evP intCR e0 (dP 0 f)) ||
            (!dvdB p (evP intCR e0 (dP 1 f)) || (!dvdB p (evP intCR e0 (dP 2 f)) ||
            anyTri C.n (fun i j k => nonT C i j k &&
              dvdB p (det3Z (ptI ch e0 i) (ptI ch e0 j) (ptI ch e0 k))))))) = true := hbox
        rw [zc f hf, zc _ z0, zc _ z1, zc _ z2] at hb
        have hb2 : anyTri C.n (fun i j k => nonT C i j k &&
            dvdB p (det3Z (ptI ch e0 i) (ptI ch e0 j) (ptI ch e0 k))) = true := hb
        obtain ⟨i, j, k, hij, hjk, hk, hg⟩ := anyTri_spec hb2
        have hg2 := andT hg
        have hz : Cg p (det3Z (ptI ch e0 i) (ptI ch e0 j) (ptI ch e0 k)) 0 := dvdB_true hp0 hg2.2
        have hz2 : Cg p (evP intCR e0 (detT ch i j k)) 0 := by
          rw [← det_ptV]; exact hz
        have hz' : Cg p (evP intCR e (detT ch i j k)) 0 := Cg.trans (evP_cg hce _) hz2
        exact absurd hz' (hc.non i j k hg2.1)

def ptL (pts : List (V3 Int)) (i : Nat) : V3 Int := nthD ⟨0, 0, 0⟩ pts i

def srB (p : Nat) (C : Cfg) (pts : List (V3 Int)) : Bool :=
  allTri C.n (fun i j k => match colB C.lines i j k with
    | true => dvdB p (det3Z (ptL pts i) (ptL pts j) (ptL pts k))
    | false => !dvdB p (det3Z (ptL pts i) (ptL pts j) (ptL pts k)))

theorem srB_sound {p : Nat} (hp0 : 0 < p) {C : Cfg} {pts : List (V3 Int)} (h : srB p C pts = true) :
    SRp p C (ptL pts) := by
  intro i j k hT
  refine all_of_sorted (n := C.n) (fun i j k =>
      (OnLine C i j k → (p : Int) ∣ det3Z (ptL pts i) (ptL pts j) (ptL pts k)) ∧
      (¬ OnLine C i j k → ¬ (p : Int) ∣ det3Z (ptL pts i) (ptL pts j) (ptL pts k)))
    ?_ ?_ ?_ i j k hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1 hT.2.2.2.2.1 hT.2.2.2.2.2
  · intro i j k hh
    refine ⟨fun ho => ?_, fun ho hd => ?_⟩
    · rw [det3Z_sw12]; exact zdvd_neg (hh.1 ho.sw12)
    · rw [det3Z_sw12] at hd; exact hh.2 (fun o => ho o.sw12) (zdvd_of_neg hd)
  · intro i j k hh
    refine ⟨fun ho => ?_, fun ho hd => ?_⟩
    · rw [det3Z_sw23]; exact zdvd_neg (hh.1 ho.sw23)
    · rw [det3Z_sw23] at hd; exact hh.2 (fun o => ho o.sw23) (zdvd_of_neg hd)
  · intro i j k hij hjk hk
    have h1 := allTri_spec h i j k hij hjk hk
    cases hc : colB C.lines i j k with
    | true =>
      have h0 : (match colB C.lines i j k with
          | true => dvdB p (det3Z (ptL pts i) (ptL pts j) (ptL pts k))
          | false => !dvdB p (det3Z (ptL pts i) (ptL pts j) (ptL pts k))) = true := h1
      rw [hc] at h0
      have h1' : dvdB p (det3Z (ptL pts i) (ptL pts j) (ptL pts k)) = true := h0
      exact ⟨fun _ => cg_zero_iff_r (dvdB_true hp0 h1'), fun ho => absurd (colB_iff_t hc) ho⟩
    | false =>
      have h0 : (match colB C.lines i j k with
          | true => dvdB p (det3Z (ptL pts i) (ptL pts j) (ptL pts k))
          | false => !dvdB p (det3Z (ptL pts i) (ptL pts j) (ptL pts k))) = true := h1
      rw [hc] at h0
      have h1' : (!dvdB p (det3Z (ptL pts i) (ptL pts j) (ptL pts k))) = true := h0
      refine ⟨fun ho => ?_, fun _ hd => dvdB_false hp0 (notT h1') (cg_zero_iff_l hd)⟩
      have := colB_of_on ho
      rw [hc] at this
      exact absurd this (fun e => Bool.noConfusion e)

end LiftP
