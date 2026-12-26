import LiftP.Defs
import LiftP.Hensel
set_option genInjectivity false
set_option genCtorIdx false
namespace LiftP
open DesignKit

theorem memN_mem : ∀ {i : Nat} {l : List Nat}, memN i l = true → i ∈ l
  | _, [], h => absurd h false_ne_true'
  | i, j :: l, h => by
    cases memN_cons h with
    | inl e => rw [e]; exact List.Mem.head _
    | inr h' => exact List.Mem.tail _ (memN_mem h')

theorem beq_refl' : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n+1 => beq_refl' n

theorem mem_memN : ∀ {i : Nat} {l : List Nat}, i ∈ l → memN i l = true
  | _, [], h => nomatch h
  | i, j :: l, h => by
    show (Nat.beq i j || memN i l) = true
    cases h with
    | head => rw [beq_refl']; rfl
    | tail _ h' => rw [mem_memN h']; cases Nat.beq i j <;> rfl

theorem onLine_of_colB {C : Cfg} {i j k : Nat} : ∀ {L : List (List Nat)}, (∀ l, l ∈ L → l ∈ C.lines) →
    colB L i j k = true → OnLine C i j k
  | [], _, h => absurd h false_ne_true'
  | l :: L, hL, h => by
    cases orT h with
    | inl h1 =>
      have a1 := andT h1
      have a2 := andT a1.2
      exact ⟨l, hL l (List.Mem.head _), memN_mem a1.1, memN_mem a2.1, memN_mem a2.2⟩
    | inr h2 => exact onLine_of_colB (fun l' hl' => hL l' (List.Mem.tail _ hl')) h2

theorem colB_of_mem {i j k : Nat} : ∀ {L : List (List Nat)} {l : List Nat}, l ∈ L →
    i ∈ l → j ∈ l → k ∈ l → colB L i j k = true
  | [], _, h, _, _, _ => nomatch h
  | l' :: L, l, h, hi, hj, hk => by
    show (onL l' i j k || colB L i j k) = true
    cases h with
    | head =>
      show ((memN i _ && (memN j _ && memN k _)) || colB L i j k) = true
      rw [mem_memN hi, mem_memN hj, mem_memN hk]; rfl
    | tail _ h' => rw [colB_of_mem h' hi hj hk]; cases onL l' i j k <;> rfl

theorem colB_iff_t {C : Cfg} {i j k : Nat} (h : colB C.lines i j k = true) : OnLine C i j k :=
  onLine_of_colB (fun _ h => h) h
theorem colB_of_on {C : Cfg} {i j k : Nat} (h : OnLine C i j k) : colB C.lines i j k = true := by
  obtain ⟨l, hl, hi, hj, hk⟩ := h
  exact colB_of_mem hl hi hj hk
theorem colB_false {C : Cfg} {i j k : Nat} (h : ¬ OnLine C i j k) : colB C.lines i j k = false := by
  cases hb : colB C.lines i j k with
  | false => rfl
  | true => exact absurd (colB_iff_t hb) h
theorem not_on_of_false {C : Cfg} {i j k : Nat} (h : colB C.lines i j k = false) : ¬ OnLine C i j k :=
  fun ho => by rw [colB_of_on ho] at h; exact absurd h (fun e => false_ne_true' e.symm)

theorem OnLine.sw12 {C : Cfg} {i j k : Nat} (h : OnLine C i j k) : OnLine C j i k := by
  obtain ⟨l, hl, hi, hj, hk⟩ := h; exact ⟨l, hl, hj, hi, hk⟩
theorem OnLine.sw23 {C : Cfg} {i j k : Nat} (h : OnLine C i j k) : OnLine C i k j := by
  obtain ⟨l, hl, hi, hj, hk⟩ := h; exact ⟨l, hl, hi, hk, hj⟩

theorem Tri.of {C : Cfg} {i j k : Nat} (h : Tri C i j k) : TriOK C i j k :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

theorem det3Z_eq (u v w : V3 Int) : det3Z u v w = det3 intCR.op u v w :=
  ringE (env [u.x, u.y, u.z, v.x, v.y, v.z, w.x, w.y, w.z])
    (.add (.sub (.mul (.v 0) (.sub (.mul (.v 4) (.v 8)) (.mul (.v 5) (.v 7))))
      (.mul (.v 1) (.sub (.mul (.v 3) (.v 8)) (.mul (.v 5) (.v 6)))))
      (.mul (.v 2) (.sub (.mul (.v 3) (.v 7)) (.mul (.v 4) (.v 6)))))
    (.add (.add (.mul (.v 0) (.add (.mul (.v 4) (.v 8)) (.neg (.mul (.v 5) (.v 7)))))
      (.mul (.v 1) (.add (.mul (.v 5) (.v 6)) (.neg (.mul (.v 3) (.v 8))))))
      (.mul (.v 2) (.add (.mul (.v 3) (.v 7)) (.neg (.mul (.v 4) (.v 6)))))) rfl

theorem det3Z_sw12 (u v w : V3 Int) : det3Z v u w = -(det3Z u v w) := by
  rw [det3Z_eq, det3Z_eq]; exact det_swap12 intCR u v w
theorem det3Z_sw23 (u v w : V3 Int) : det3Z u w v = -(det3Z u v w) := by
  rw [det3Z_eq, det3Z_eq]; exact det_swap23 intCR u v w

theorem zdvd_neg {N a : Int} (h : N ∣ a) : N ∣ -a := by
  obtain ⟨c, hc⟩ := h
  exact ⟨-c, by rw [hc, zmul_neg]⟩
theorem zdvd_of_neg {N a : Int} (h : N ∣ -a) : N ∣ a := by
  have := zdvd_neg h
  rwa [show -(-a) = a from Int.neg_neg a] at this

theorem SRp.srw {p : Nat} (hp : IsPrime p) {C : Cfg} {P : Nat → V3 Int} (h : SRp p C P) :
    SRW (resP p hp) C P := by
  intro i j k hi hj hk ij ik jk
  have h1 := h i j k ⟨hi, hj, hk, ij, ik, jk⟩
  refine ⟨fun hc => ?_, fun hc hz => ?_⟩
  · have := h1.1 (colB_iff_t hc)
    rw [det3Z_eq] at this
    exact cg_zero_iff_l this
  · apply h1.2 (not_on_of_false hc)
    rw [det3Z_eq]; exact cg_zero_iff_r hz

theorem SRK.srw {K : Type} {F : DField K} {C : Cfg} {P : Nat → V3 K} (h : SRK F C P) :
    SRW F.res C P := by
  intro i j k hi hj hk ij ik jk
  have h1 := h i j k ⟨hi, hj, hk, ij, ik, jk⟩
  exact ⟨fun hc => h1.1 (colB_iff_t hc), fun hc => h1.2 (not_on_of_false hc)⟩

theorem PEq_resP {p : Nat} (hp : IsPrime p) {u v : V3 Int} (h : (resP p hp).PEq u v) : PEqp p u v := by
  obtain ⟨a, b, ha, hb, hx, hy, hz⟩ := h
  exact ⟨a, b, fun h' => ha (cg_zero_iff_l h'), fun h' => hb (cg_zero_iff_l h'),
    cg_zero_iff_r hx, cg_zero_iff_r hy, cg_zero_iff_r hz⟩

theorem cgW {p : Nat} (hp : IsPrime p) {a b : Int} (h : Cg p a b) : (resP p hp).Cg a b := by
  obtain ⟨z, hz⟩ := h
  exact ⟨z, by rw [zsub0]; exact hz⟩
theorem cgW' {p : Nat} (hp : IsPrime p) {a b : Int} (h : (resP p hp).Cg a b) : Cg p a b := by
  obtain ⟨z, hz⟩ := h
  exact ⟨z, by rw [← zsub0 (a - b)]; exact hz⟩

theorem ptV_eq (ch : Chart) (e : Env Int) (i : Nat) : ptV intCR ch e i = mapV (evP intCR e) (ptP ch i) :=
  (evP_pt intCR e ch i).symm

theorem ptV_cg {N : Nat} {e e' : Env Int} (h : CgE N e e') (ch : Chart) (i : Nat) :
    Cg N (ptV intCR ch e i).x (ptV intCR ch e' i).x ∧ Cg N (ptV intCR ch e i).y (ptV intCR ch e' i).y ∧
    Cg N (ptV intCR ch e i).z (ptV intCR ch e' i).z := by
  rw [ptV_eq, ptV_eq]
  exact ⟨evP_cg h _, evP_cg h _, evP_cg h _⟩

theorem det_ptV (ch : Chart) (e : Env Int) (i j k : Nat) :
    det3Z (ptV intCR ch e i) (ptV intCR ch e j) (ptV intCR ch e k) = evP intCR e (detT ch i j k) := by
  rw [det3Z_eq, evP_detT]; rfl

theorem lift_of_point {p : Nat} (hp : IsPrime p) {C : Cfg} {ch : Chart} {P : Nat → V3 Int}
    {M : M3 Int} {e e' : Env Int} (hM : ¬ (resP p hp).Z (detM intCR.op M))
    (hpe : ∀ i, i < C.n → (resP p hp).PEq (ptV intCR ch e i) (mulMV intCR.op M (P i)))
    (hcg : CgE p e' e)
    (hcol : ∀ i j k, i < j → j < k → k < C.n → colB C.lines i j k = true →
      Cg (p * p) (evP intCR e' (detT ch i j k)) 0) : Lift2 p C P := by
  let W := resP p hp
  let Q : Nat → V3 Int := fun i => mulMV intCR.op (adjM intCR.op M) (ptV intCR ch e' i)
  refine ⟨Q, fun i hi => ?_, ?_⟩
  · have c1 := ptV_cg hcg ch i
    have h1 : W.PEq (ptV intCR ch e' i) (mulMV intCR.op M (P i)) := by
      refine Res.PEq.of_cg W ?_ (hpe i hi)
      exact ⟨cgW hp c1.1, cgW hp c1.2.1, cgW hp c1.2.2⟩
    have h2 := Res.PEq.mat W (adjM intCR.op M) h1
    rw [adj_mul] at h2
    exact PEq_resP hp (Res.PEq.trans W h2 (Res.PEq.of_smul W hM (P i)))
  · intro i j k hT
    refine all_of_sorted (n := C.n) (fun i j k => OnLine C i j k → ((p * p : Nat) : Int) ∣ det3Z (Q i) (Q j) (Q k))
      ?_ ?_ ?_ i j k hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1 hT.2.2.2.2.1 hT.2.2.2.2.2
    · intro i j k h ho
      rw [det3Z_sw12]; exact zdvd_neg (h ho.sw12)
    · intro i j k h ho
      rw [det3Z_sw23]; exact zdvd_neg (h ho.sw23)
    · intro i j k hij hjk hk ho
      show ((p * p : Nat) : Int) ∣ det3Z (mulMV intCR.op (adjM intCR.op M) (ptV intCR ch e' i))
        (mulMV intCR.op (adjM intCR.op M) (ptV intCR ch e' j)) (mulMV intCR.op (adjM intCR.op M) (ptV intCR ch e' k))
      rw [det3Z_eq, det_mul, ← det3Z_eq, det_ptV]
      have := hcol i j k hij hjk hk (colB_of_on ho)
      exact cg_zero_iff_r (cg_zero_mul _ this)

end LiftP
