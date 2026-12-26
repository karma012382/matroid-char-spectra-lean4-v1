import SignP.Basic
set_option genInjectivity false
set_option genCtorIdx false
namespace SignP
open LiftP DesignKit

structure Dm {R : Type} (S : CR R) : Prop where
  dec : ∀ a : R, a = S.zero ∨ a ≠ S.zero
  mz : ∀ a b : R, S.mul a b = S.zero → a = S.zero ∨ b = S.zero

theorem DField.dm {K : Type} (F : DField K) : Dm F.toCR := ⟨F.dec, fun _ _ h => F.mul_eq_zero h⟩
theorem int_dm : Dm intCR := ⟨fun a => by
    cases Int.decEq a 0 with
    | isTrue h => exact Or.inl h
    | isFalse h => exact Or.inr h, fun _ _ h => zmul_eq_zero h⟩

structure Fm (R : Type) where
  c : R
  t : Nat → Int

section
variable {R : Type} (S : CR R)

def ev (τ : Nat → R) : Nat → Fm R → R
  | 0, f => f.c
  | n+1, f => S.add (ev τ n f) (S.mul (S.ofInt (f.t n)) (τ n))

def NZ (n : Nat) (f : Fm R) : Prop := (∃ i, i < n ∧ S.ofInt (f.t i) ≠ S.zero) ∨ f.c ≠ S.zero

def fsub (f g : Fm R) : Fm R := ⟨S.op.sub f.c g.c, fun x => f.t x - g.t x⟩

theorem ev_congr {τ τ' : Nat → R} : ∀ {n : Nat} {f : Fm R}, (∀ i, i < n → τ i = τ' i) → ev S τ n f = ev S τ' n f
  | 0, _, _ => rfl
  | n+1, f, h => by
    show S.add (ev S τ n f) _ = S.add (ev S τ' n f) _
    rw [ev_congr (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem ev_shift (τ : Nat → R) (c a : R) (t : Nat → Int) :
    ∀ n, ev S τ n ⟨S.add c a, t⟩ = S.add (ev S τ n ⟨c, t⟩) a
  | 0 => rfl
  | n+1 => by
    show S.add (ev S τ n ⟨S.add c a, t⟩) _ = S.add (S.add (ev S τ n ⟨c, t⟩) _) a
    rw [ev_shift τ c a t n, S.add_assoc, S.add_comm a, ← S.add_assoc]

theorem ev_sub (τ : Nat → R) (f g : Fm R) : ∀ n, ev S τ n (fsub S f g) = S.op.sub (ev S τ n f) (ev S τ n g)
  | 0 => rfl
  | n+1 => by
    show S.add (ev S τ n (fsub S f g)) (S.mul (S.ofInt (f.t n - g.t n)) (τ n))
      = S.op.sub (S.add (ev S τ n f) (S.mul (S.ofInt (f.t n)) (τ n))) (S.add (ev S τ n g) (S.mul (S.ofInt (g.t n)) (τ n)))
    rw [ev_sub τ f g n, Int.sub_eq_add_neg, S.ofInt_add, S.ofInt_neg]
    exact ringR S (envR S.zero [ev S τ n f, ev S τ n g, S.ofInt (f.t n), S.ofInt (g.t n), τ n])
      (.add (eop.sub (.v 0) (.v 1)) (.mul (.add (.v 2) (.neg (.v 3))) (.v 4)))
      (eop.sub (.add (.v 0) (.mul (.v 2) (.v 4))) (.add (.v 1) (.mul (.v 3) (.v 4)))) (by decide +kernel)

theorem ev_const (τ : Nat → R) {f : Fm R} (h : ∀ x, f.t x = 0) : ∀ n, ev S τ n f = f.c
  | 0 => rfl
  | n+1 => by
    show S.add (ev S τ n f) (S.mul (S.ofInt (f.t n)) (τ n)) = f.c
    rw [ev_const τ h n, h n, S.ofInt_zero, S.zero_mul, S.add_zero]

variable {S} (D : Dm S)
include D

theorem dm_eq (a b : R) : a = b ∨ a ≠ b := by
  cases D.dec (S.op.sub a b) with
  | inl h => exact Or.inl (S.eq_of_sub h)
  | inr h => exact Or.inr (fun e => h (by rw [e]; exact S.add_neg b))

theorem pick {m : Nat} (h : AtLeast R m) (fs : List (Fm R)) (hl : fs.length < m) (n : Nat) :
    ∃ u, ∀ f, f ∈ fs → S.add f.c (S.mul (S.ofInt (f.t n)) u) ≠ S.zero ∨ S.ofInt (f.t n) = S.zero := by
  obtain ⟨e, he⟩ := h
  let d : Fm R := ⟨S.zero, fun _ => 0⟩
  have h1 : ∀ i j, (S.add (nthD d fs j).c (S.mul (S.ofInt ((nthD d fs j).t n)) (e i)) ≠ S.zero ∨
        S.ofInt ((nthD d fs j).t n) = S.zero) ∨
      (S.add (nthD d fs j).c (S.mul (S.ofInt ((nthD d fs j).t n)) (e i)) = S.zero ∧
        S.ofInt ((nthD d fs j).t n) ≠ S.zero) := fun i j => by
    cases D.dec (S.ofInt ((nthD d fs j).t n)) with
    | inl h => exact Or.inl (Or.inr h)
    | inr h => cases D.dec (S.add (nthD d fs j).c (S.mul (S.ofInt ((nthD d fs j).t n)) (e i))) with
      | inl h' => exact Or.inr ⟨h', h⟩
      | inr h' => exact Or.inl (Or.inl h')
  have h2 := dec_all (n := m) (fun i => (dec_all (h1 i) fs.length).symm)
  cases h2 with
  | inr h3 =>
    obtain ⟨i, _, hi⟩ := h3
    refine ⟨e i, fun f hf => ?_⟩
    obtain ⟨j, hj, ej⟩ := mem_nth d hf
    have := hi j hj
    rw [ej] at this; exact this
  | inl h3 =>
    exfalso
    obtain ⟨g, hg⟩ := fchoice 0 m h3
    refine absurd (pigeon g (fun i hi => (hg i hi).1) (fun i j hi hj eij => ?_)) (Nat.not_le_of_lt hl)
    apply he i j hi hj
    have a := (hg i hi).2
    have b := (hg j hj).2
    rw [eij] at a

    have c1 : S.mul (S.ofInt ((nthD d fs (g j)).t n)) (e i) = S.mul (S.ofInt ((nthD d fs (g j)).t n)) (e j) :=
      S.add_cancel (a.1.trans b.1.symm)
    have c2 : S.mul (S.ofInt ((nthD d fs (g j)).t n)) (S.op.sub (e i) (e j)) = S.zero := by
      show S.mul _ (S.add (e i) (S.neg (e j))) = S.zero
      rw [S.mul_add, S.mul_neg, c1, S.add_neg]
    cases D.mz _ _ c2 with
    | inl h => exact absurd h b.2
    | inr h => exact S.eq_of_sub h
where
  mem_nth (d : Fm R) {f : Fm R} : ∀ {l : List (Fm R)}, f ∈ l → ∃ j, j < l.length ∧ nthD d l j = f
    | _ :: l, h => by
      cases h with
      | head => exact ⟨0, Nat.succ_pos _, rfl⟩
      | tail _ h' => obtain ⟨j, hj, e⟩ := mem_nth d h'; exact ⟨j+1, Nat.succ_lt_succ hj, e⟩

def absorb (S : CR R) (n : Nat) (u : R) : List (Fm R) → List (Fm R)
  | [] => []
  | f :: l => ⟨S.add f.c (S.mul (S.ofInt (f.t n)) u), f.t⟩ :: absorb S n u l

omit D in
theorem absorb_len (n : Nat) (u : R) : ∀ l, (absorb S n u l).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (absorb_len n u l)
omit D in
theorem absorb_mem (n : Nat) (u : R) {f : Fm R} : ∀ {l}, f ∈ l →
    (⟨S.add f.c (S.mul (S.ofInt (f.t n)) u), f.t⟩ : Fm R) ∈ absorb S n u l
  | _ :: l, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (absorb_mem n u h')
omit D in
theorem mem_absorb (n : Nat) (u : R) {g : Fm R} : ∀ {l}, g ∈ absorb S n u l →
    ∃ f, f ∈ l ∧ g = ⟨S.add f.c (S.mul (S.ofInt (f.t n)) u), f.t⟩
  | f :: l, h => by
    cases h with
    | head => exact ⟨f, List.Mem.head _, rfl⟩
    | tail _ h' => obtain ⟨f', hf, e⟩ := mem_absorb n u h'; exact ⟨f', List.Mem.tail _ hf, e⟩

theorem greedy {m : Nat} (h : AtLeast R m) : ∀ (n : Nat) (fs : List (Fm R)), fs.length < m →
    (∀ f, f ∈ fs → NZ S n f) → ∃ τ : Nat → R, ∀ f, f ∈ fs → ev S τ n f ≠ S.zero
  | 0, fs, _, hz => ⟨fun _ => S.zero, fun f hf => (hz f hf).elim
      (fun ⟨i, hi, _⟩ => absurd hi (Nat.not_lt_zero i)) id⟩
  | n+1, fs, hl, hz => by
    obtain ⟨u, hu⟩ := pick D h fs hl n
    have hz' : ∀ g, g ∈ absorb S n u fs → NZ S n g := by
      intro g hg
      obtain ⟨f, hf, e⟩ := mem_absorb n u hg
      rw [e]
      have step : S.ofInt (f.t n) ≠ S.zero → NZ S n ⟨S.add f.c (S.mul (S.ofInt (f.t n)) u), f.t⟩ := fun hn =>
        (hu f hf).elim Or.inr (fun h0 => absurd h0 hn)
      cases hz f hf with
      | inl h1 =>
        obtain ⟨i, hi, hne⟩ := h1
        cases lt_cases_succ hi with
        | inl hl => exact Or.inl ⟨i, hl, hne⟩
        | inr he => rw [he] at hne; exact step hne
      | inr hc =>
        cases D.dec (S.ofInt (f.t n)) with
        | inr hn => exact step hn
        | inl h0 =>
          refine Or.inr ?_
          show S.add f.c (S.mul (S.ofInt (f.t n)) u) ≠ S.zero
          rw [h0, S.zero_mul, S.add_zero]; exact hc
    obtain ⟨τ, hτ⟩ := greedy h n (absorb S n u fs) (by rw [absorb_len]; exact hl) hz'
    refine ⟨fun i => bif Nat.beq i n then u else τ i, fun f hf => ?_⟩
    have h1 := hτ _ (absorb_mem n u hf)
    rw [ev_shift] at h1
    show S.add (ev S _ n f) (S.mul (S.ofInt (f.t n)) (bif Nat.beq n n then u else τ n)) ≠ S.zero
    rw [beq_refl', ev_congr S (τ' := τ) (fun i hi => by
      show (bif Nat.beq i n then u else τ i) = τ i
      rw [nbeqF (Nat.ne_of_lt hi)]; rfl)]
    exact h1

end

def prI (n : Nat) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, acc => acc
  | m+1, acc => (m, n) :: prI n m acc

def prs : Nat → List (Nat × Nat)
  | 0 => []
  | n+1 => prI n n (prs n)
def tpI (n : Nat) : List (Nat × Nat) → List (Nat × Nat × Nat) → List (Nat × Nat × Nat)
  | [], acc => acc
  | x :: l, acc => (x.1, x.2, n) :: tpI n l acc

def tps : Nat → List (Nat × Nat × Nat)
  | 0 => []
  | n+1 => tpI n (prs n) (tps n)

def C2 : Nat → Nat
  | 0 => 0
  | n+1 => n + C2 n
def C3 : Nat → Nat
  | 0 => 0
  | n+1 => C2 n + C3 n

theorem prI_len (n : Nat) (acc) : ∀ m, (prI n m acc).length = m + acc.length
  | 0 => (Nat.zero_add _).symm
  | m+1 => by
    show (prI n m acc).length + 1 = m + 1 + acc.length
    rw [prI_len n acc m, Nat.succ_add]
theorem prs_len : ∀ n, (prs n).length = C2 n
  | 0 => rfl
  | n+1 => by show (prI n n (prs n)).length = n + C2 n; rw [prI_len, prs_len n]
theorem tpI_len (n : Nat) (acc) : ∀ l, (tpI n l acc).length = l.length + acc.length
  | [] => (Nat.zero_add _).symm
  | _ :: l => by
    show (tpI n l acc).length + 1 = l.length + 1 + acc.length
    rw [tpI_len n acc l, Nat.succ_add]
theorem tps_len : ∀ n, (tps n).length = C3 n
  | 0 => rfl
  | n+1 => by show (tpI n (prs n) (tps n)).length = C2 n + C3 n; rw [tpI_len, prs_len, tps_len n]

theorem prI_acc {n : Nat} {acc : List (Nat × Nat)} {x} (h : x ∈ acc) : ∀ m, x ∈ prI n m acc
  | 0 => h
  | m+1 => List.Mem.tail _ (prI_acc h m)
theorem prI_mem {n i : Nat} {acc} : ∀ {m}, i < m → (i, n) ∈ prI n m acc
  | 0, h => absurd h (Nat.not_lt_zero i)
  | m+1, h => by
    cases lt_cases_succ h with
    | inl hl => exact List.Mem.tail _ (prI_mem hl)
    | inr he => rw [he]; exact List.Mem.head _
theorem prs_mem {i j : Nat} (hij : i < j) : ∀ {n}, j < n → (i, j) ∈ prs n
  | 0, h => absurd h (Nat.not_lt_zero j)
  | n+1, h => by
    cases lt_cases_succ h with
    | inl hl => exact prI_acc (prs_mem hij hl) n
    | inr he => subst he; exact prI_mem hij
theorem tpI_acc {n : Nat} {acc} {x : Nat × Nat × Nat} (h : x ∈ acc) : ∀ l, x ∈ tpI n l acc
  | [] => h
  | _ :: l => List.Mem.tail _ (tpI_acc h l)
theorem tpI_mem {n i j : Nat} {acc} : ∀ {l}, (i, j) ∈ l → (i, j, n) ∈ tpI n l acc
  | _ :: l, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (tpI_mem h')
theorem tps_mem {i j k : Nat} (hij : i < j) (hjk : j < k) : ∀ {n}, k < n → (i, j, k) ∈ tps n
  | 0, h => absurd h (Nat.not_lt_zero k)
  | n+1, h => by
    cases lt_cases_succ h with
    | inl hl => exact tpI_acc (tps_mem hij hjk hl) (prs n)
    | inr he => subst he; exact tpI_mem (prs_mem hij hjk)

theorem C2_closed : ∀ n, 2 * C2 (n+1) = (n+1) * n
  | 0 => rfl
  | n+1 => by
    show 2 * (n + 1 + C2 (n+1)) = (n + 2) * (n+1)
    rw [Nat.mul_add, C2_closed n]
    show 2 * (n+1) + (n+1) * n = (n+2) * (n+1)
    rw [Nat.mul_comm (n+2), Nat.mul_comm 2, ← Nat.mul_add, Nat.add_comm 2 n]

end SignP
