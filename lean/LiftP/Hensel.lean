import LiftP.Cert
set_option genInjectivity false
set_option genCtorIdx false
namespace LiftP
open DesignKit

theorem lc4 {a b c d e f g h l r : Int} (h1 : a = b) (h2 : c = d) (h3 : e = f) (h4 : g = h)
    (x y z w : Int) (H : l - r = x * (a - b) + y * (c - d) + z * (e - f) + w * (g - h)) : l = r := by
  rw [h1, h2, h3, h4, zsub_self, zsub_self, zsub_self, zsub_self, zmul_zero, zmul_zero, zmul_zero,
    zmul_zero, zadd_zero, zadd_zero, zadd_zero] at H
  exact zeq_of_sub H

def exdiv (x : Int) (N : Nat) : Int :=
  match x with
  | .ofNat n => Int.ofNat (n / N)
  | .negSucc n => -(Int.ofNat ((n+1) / N))

theorem nat_div_exact {n N c : Nat} (hN : 0 < N) (h : n = N * c) : n / N = c :=
  div_eq_of (by rw [h]; rfl) hN

theorem exdiv_spec {N : Nat} (hN : 0 < N) : ∀ {x : Int}, Cg N x 0 → x = (N : Int) * exdiv x N
  | .ofNat n, h => by
    obtain ⟨c, hc⟩ := dvd_of_cg (a := n) h
    show Int.ofNat n = (N : Int) * Int.ofNat (n / N)
    rw [nat_div_exact hN hc, hc]; rfl
  | .negSucc n, h => by
    have h' : Cg N ((n+1 : Nat) : Int) 0 := by
      obtain ⟨z, hz⟩ := h
      refine ⟨-z, ?_⟩
      have hz' : -((n+1 : Nat) : Int) - 0 = (N:Int) * z := hz
      exact lc1 hz' (-1) (ring3 ((n+1 : Nat) : Int) (N:Int) z
        (fun m N z => (m - 0) - N * -z) (fun m N z => (-1) * ((-m - 0) - N * z)) rfl)
    obtain ⟨c, hc⟩ := dvd_of_cg h'
    show -(((n+1 : Nat) : Int)) = (N : Int) * -(Int.ofNat ((n+1) / N))
    rw [nat_div_exact hN hc, hc, zmul_neg]; rfl

def Env.sh (e : Env Int) : Nat → Int → Env Int
  | 0, h => ⟨e.x + h, e.y, e.z⟩
  | 1, h => ⟨e.x, e.y + h, e.z⟩
  | _, h => ⟨e.x, e.y, e.z + h⟩

def CgE (N : Nat) (e e' : Env Int) : Prop := Cg N e.x e'.x ∧ Cg N e.y e'.y ∧ Cg N e.z e'.z

theorem CgE.refl (N : Nat) (e : Env Int) : CgE N e e := ⟨Cg.refl N _, Cg.refl N _, Cg.refl N _⟩
theorem CgE.symm {N : Nat} {e e' : Env Int} (h : CgE N e e') : CgE N e' e :=
  ⟨Cg.symm h.1, Cg.symm h.2.1, Cg.symm h.2.2⟩
theorem CgE.trans {N : Nat} {e e' e'' : Env Int} (h : CgE N e e') (h' : CgE N e' e'') : CgE N e e'' :=
  ⟨Cg.trans h.1 h'.1, Cg.trans h.2.1 h'.2.1, Cg.trans h.2.2 h'.2.2⟩

theorem cg_shift (N : Nat) (a t : Int) : Cg N (a + (N:Int) * t) a :=
  ⟨t, ring3 a (N:Int) t (fun a N t => a + N * t - a) (fun _ N t => N * t) rfl⟩

theorem CgE.sh (N : Nat) (e : Env Int) (r : Nat) (t : Int) : CgE N (e.sh r ((N:Int) * t)) e := by
  match r with
  | 0 => exact ⟨cg_shift N _ _, Cg.refl N _, Cg.refl N _⟩
  | 1 => exact ⟨Cg.refl N _, cg_shift N _ _, Cg.refl N _⟩
  | _+2 => exact ⟨Cg.refl N _, Cg.refl N _, cg_shift N _ _⟩

theorem cg_weaken {N M : Nat} {a b : Int} (h : Cg (N * M) a b) : Cg N a b := by
  obtain ⟨z, hz⟩ := h
  exact ⟨(M:Int) * z, by rw [hz]; exact zmul_assoc (N:Int) (M:Int) z⟩
theorem cg_weaken_r {N M : Nat} {a b : Int} (h : Cg (N * M) a b) : Cg M a b := by
  obtain ⟨z, hz⟩ := h
  exact ⟨(N:Int) * z, by
    rw [hz]
    exact ring3 (N:Int) (M:Int) z (fun N M z => N * M * z) (fun N M z => M * (N * z)) rfl⟩
theorem CgE.weaken_r {N M : Nat} {e e' : Env Int} (h : CgE (N * M) e e') : CgE M e e' :=
  ⟨cg_weaken_r h.1, cg_weaken_r h.2.1, cg_weaken_r h.2.2⟩
theorem CgE.weaken {N M : Nat} {e e' : Env Int} (h : CgE (N * M) e e') : CgE N e e' :=
  ⟨cg_weaken h.1, cg_weaken h.2.1, cg_weaken h.2.2⟩

theorem pw_cg {N : Nat} {x x' : Int} (h : Cg N x x') : ∀ n, Cg N (pw intCR x n) (pw intCR x' n)
  | 0 => Cg.refl N _
  | n+1 => Cg.mul (pw_cg h n) h

theorem evP_cg {N : Nat} {e e' : Env Int} (h : CgE N e e') : ∀ p, Cg N (evP intCR e p) (evP intCR e' p)
  | [] => Cg.refl N _
  | t :: p => Cg.add (Cg.mul (Cg.refl N (t.2))
      (Cg.mul (Cg.mul (pw_cg h.1 t.1.a) (pw_cg h.2.1 t.1.b)) (pw_cg h.2.2 t.1.c))) (evP_cg h p)

theorem pw_shift (x h : Int) : ∀ n, ∃ w, pw intCR (x + h) (n+1)
    = pw intCR x (n+1) + h * ((((n+1 : Nat) : Int)) * pw intCR x n) + h * h * w
  | 0 => ⟨0, by
      show 1 * (x + h) = 1 * x + h * (1 * 1) + h * h * 0
      exact ring2 x h (fun x h => 1 * (x + h)) (fun x h => 1 * x + h * (1 * 1) + h * h * 0) rfl⟩
  | n+1 => by
    obtain ⟨w, hw⟩ := pw_shift x h n
    refine ⟨(((n+1 : Nat) : Int)) * pw intCR x n + w * (x + h), ?_⟩
    show pw intCR (x + h) (n+1) * (x + h)
      = pw intCR x n * x * x + h * ((((n+1 : Nat) : Int) + 1) * (pw intCR x n * x))
        + h * h * ((((n+1 : Nat) : Int)) * pw intCR x n + w * (x + h))
    rw [hw]
    show (pw intCR x n * x + h * ((((n+1 : Nat) : Int)) * pw intCR x n) + h * h * w) * (x + h) = _
    exact ring5 (pw intCR x n) x h w (((n+1 : Nat) : Int))
      (fun Y x h w c => (Y * x + h * (c * Y) + h * h * w) * (x + h))
      (fun Y x h w c => Y * x * x + h * ((c + 1) * (Y * x)) + h * h * (c * Y + w * (x + h))) rfl

theorem taylor0 (e : Env Int) (h : Int) : ∀ p, ∃ w,
    evP intCR (e.sh 0 h) p = evP intCR e p + h * evP intCR e (dA p) + h * h * w
  | [] => ⟨0, by show (0:Int) = 0 + h * 0 + h * h * 0; exact ring1 h (fun h => 0) (fun h => 0 + h * 0 + h * h * 0) rfl⟩
  | (⟨a, b, c⟩, c') :: p => by
    obtain ⟨w, hw⟩ := taylor0 e h p
    cases a with
    | zero =>
      refine ⟨w, ?_⟩
      show c' * (1 * pw intCR e.y b * pw intCR e.z c) + evP intCR (e.sh 0 h) p
        = c' * (1 * pw intCR e.y b * pw intCR e.z c) + evP intCR e p + h * evP intCR e (dA p) + h * h * w
      rw [hw]
      exact ring5 (c' * (1 * pw intCR e.y b * pw intCR e.z c)) (evP intCR e p) h (evP intCR e (dA p)) w
        (fun A P h D w => A + (P + h * D + h * h * w)) (fun A P h D w => A + P + h * D + h * h * w) rfl
    | succ k =>
      obtain ⟨u, hu⟩ := pw_shift e.x h k
      refine ⟨c' * (u * pw intCR e.y b * pw intCR e.z c) + w, ?_⟩
      show c' * (pw intCR (e.x + h) (k+1) * pw intCR e.y b * pw intCR e.z c) + evP intCR (e.sh 0 h) p
        = c' * (pw intCR e.x (k+1) * pw intCR e.y b * pw intCR e.z c) + evP intCR e p
          + h * (c' * ((k+1 : Nat) : Int) * (pw intCR e.x k * pw intCR e.y b * pw intCR e.z c) + evP intCR e (dA p))
          + h * h * (c' * (u * pw intCR e.y b * pw intCR e.z c) + w)
      rw [hu, hw]
      show c' * ((pw intCR e.x k * e.x + h * (((k+1 : Nat) : Int) * pw intCR e.x k) + h * h * u)
          * pw intCR e.y b * pw intCR e.z c) + (evP intCR e p + h * evP intCR e (dA p) + h * h * w) = _
      exact ringE (env [c', pw intCR e.x k, e.x, h, ((k+1 : Nat) : Int), u, pw intCR e.y b, pw intCR e.z c,
          evP intCR e p, evP intCR e (dA p), w])
        (.add (.mul (.v 0) (.mul (.mul (.add (.add (.mul (.v 1) (.v 2)) (.mul (.v 3) (.mul (.v 4) (.v 1))))
            (.mul (.mul (.v 3) (.v 3)) (.v 5))) (.v 6)) (.v 7)))
          (.add (.add (.v 8) (.mul (.v 3) (.v 9))) (.mul (.mul (.v 3) (.v 3)) (.v 10))))
        (.add (.add (.add (.mul (.v 0) (.mul (.mul (.mul (.v 1) (.v 2)) (.v 6)) (.v 7))) (.v 8))
            (.mul (.v 3) (.add (.mul (.mul (.v 0) (.v 4)) (.mul (.mul (.v 1) (.v 6)) (.v 7))) (.v 9))))
          (.mul (.mul (.v 3) (.v 3)) (.add (.mul (.v 0) (.mul (.mul (.v 5) (.v 6)) (.v 7))) (.v 10)))) rfl

theorem taylor1 (e : Env Int) (h : Int) : ∀ p, ∃ w,
    evP intCR (e.sh 1 h) p = evP intCR e p + h * evP intCR e (dB p) + h * h * w
  | [] => ⟨0, by show (0:Int) = 0 + h * 0 + h * h * 0; exact ring1 h (fun h => 0) (fun h => 0 + h * 0 + h * h * 0) rfl⟩
  | (⟨a, b, c⟩, c') :: p => by
    obtain ⟨w, hw⟩ := taylor1 e h p
    cases b with
    | zero =>
      refine ⟨w, ?_⟩
      show c' * (pw intCR e.x a * 1 * pw intCR e.z c) + evP intCR (e.sh 1 h) p
        = c' * (pw intCR e.x a * 1 * pw intCR e.z c) + evP intCR e p + h * evP intCR e (dB p) + h * h * w
      rw [hw]
      exact ring5 (c' * (pw intCR e.x a * 1 * pw intCR e.z c)) (evP intCR e p) h (evP intCR e (dB p)) w
        (fun A P h D w => A + (P + h * D + h * h * w)) (fun A P h D w => A + P + h * D + h * h * w) rfl
    | succ k =>
      obtain ⟨u, hu⟩ := pw_shift e.y h k
      refine ⟨c' * (pw intCR e.x a * u * pw intCR e.z c) + w, ?_⟩
      show c' * (pw intCR e.x a * pw intCR (e.y + h) (k+1) * pw intCR e.z c) + evP intCR (e.sh 1 h) p
        = c' * (pw intCR e.x a * pw intCR e.y (k+1) * pw intCR e.z c) + evP intCR e p
          + h * (c' * ((k+1 : Nat) : Int) * (pw intCR e.x a * pw intCR e.y k * pw intCR e.z c) + evP intCR e (dB p))
          + h * h * (c' * (pw intCR e.x a * u * pw intCR e.z c) + w)
      rw [hu, hw]
      show c' * (pw intCR e.x a * (pw intCR e.y k * e.y + h * (((k+1 : Nat) : Int) * pw intCR e.y k) + h * h * u)
          * pw intCR e.z c) + (evP intCR e p + h * evP intCR e (dB p) + h * h * w) = _
      exact ringE (env [c', pw intCR e.y k, e.y, h, ((k+1 : Nat) : Int), u, pw intCR e.x a, pw intCR e.z c,
          evP intCR e p, evP intCR e (dB p), w])
        (.add (.mul (.v 0) (.mul (.mul (.v 6) (.add (.add (.mul (.v 1) (.v 2)) (.mul (.v 3) (.mul (.v 4) (.v 1))))
            (.mul (.mul (.v 3) (.v 3)) (.v 5)))) (.v 7)))
          (.add (.add (.v 8) (.mul (.v 3) (.v 9))) (.mul (.mul (.v 3) (.v 3)) (.v 10))))
        (.add (.add (.add (.mul (.v 0) (.mul (.mul (.v 6) (.mul (.v 1) (.v 2))) (.v 7))) (.v 8))
            (.mul (.v 3) (.add (.mul (.mul (.v 0) (.v 4)) (.mul (.mul (.v 6) (.v 1)) (.v 7))) (.v 9))))
          (.mul (.mul (.v 3) (.v 3)) (.add (.mul (.v 0) (.mul (.mul (.v 6) (.v 5)) (.v 7))) (.v 10)))) rfl

theorem taylor2 (e : Env Int) (h : Int) : ∀ p, ∃ w,
    evP intCR (e.sh 2 h) p = evP intCR e p + h * evP intCR e (dC p) + h * h * w
  | [] => ⟨0, by show (0:Int) = 0 + h * 0 + h * h * 0; exact ring1 h (fun h => 0) (fun h => 0 + h * 0 + h * h * 0) rfl⟩
  | (⟨a, b, c⟩, c') :: p => by
    obtain ⟨w, hw⟩ := taylor2 e h p
    cases c with
    | zero =>
      refine ⟨w, ?_⟩
      show c' * (pw intCR e.x a * pw intCR e.y b * 1) + evP intCR (e.sh 2 h) p
        = c' * (pw intCR e.x a * pw intCR e.y b * 1) + evP intCR e p + h * evP intCR e (dC p) + h * h * w
      rw [hw]
      exact ring5 (c' * (pw intCR e.x a * pw intCR e.y b * 1)) (evP intCR e p) h (evP intCR e (dC p)) w
        (fun A P h D w => A + (P + h * D + h * h * w)) (fun A P h D w => A + P + h * D + h * h * w) rfl
    | succ k =>
      obtain ⟨u, hu⟩ := pw_shift e.z h k
      refine ⟨c' * (pw intCR e.x a * pw intCR e.y b * u) + w, ?_⟩
      show c' * (pw intCR e.x a * pw intCR e.y b * pw intCR (e.z + h) (k+1)) + evP intCR (e.sh 2 h) p
        = c' * (pw intCR e.x a * pw intCR e.y b * pw intCR e.z (k+1)) + evP intCR e p
          + h * (c' * ((k+1 : Nat) : Int) * (pw intCR e.x a * pw intCR e.y b * pw intCR e.z k) + evP intCR e (dC p))
          + h * h * (c' * (pw intCR e.x a * pw intCR e.y b * u) + w)
      rw [hu, hw]
      show c' * (pw intCR e.x a * pw intCR e.y b * (pw intCR e.z k * e.z + h * (((k+1 : Nat) : Int) * pw intCR e.z k) + h * h * u))
          + (evP intCR e p + h * evP intCR e (dC p) + h * h * w) = _
      exact ringE (env [c', pw intCR e.z k, e.z, h, ((k+1 : Nat) : Int), u, pw intCR e.x a, pw intCR e.y b,
          evP intCR e p, evP intCR e (dC p), w])
        (.add (.mul (.v 0) (.mul (.mul (.v 6) (.v 7)) (.add (.add (.mul (.v 1) (.v 2)) (.mul (.v 3) (.mul (.v 4) (.v 1))))
            (.mul (.mul (.v 3) (.v 3)) (.v 5)))))
          (.add (.add (.v 8) (.mul (.v 3) (.v 9))) (.mul (.mul (.v 3) (.v 3)) (.v 10))))
        (.add (.add (.add (.mul (.v 0) (.mul (.mul (.v 6) (.v 7)) (.mul (.v 1) (.v 2)))) (.v 8))
            (.mul (.v 3) (.add (.mul (.mul (.v 0) (.v 4)) (.mul (.mul (.v 6) (.v 7)) (.v 1))) (.v 9))))
          (.mul (.mul (.v 3) (.v 3)) (.add (.mul (.v 0) (.mul (.mul (.v 6) (.v 7)) (.v 5))) (.v 10)))) rfl

theorem taylor (e : Env Int) (r : Nat) (h : Int) (p : Pol) : ∃ w,
    evP intCR (e.sh r h) p = evP intCR e p + h * evP intCR e (dP r p) + h * h * w := by
  match r with
  | 0 => exact taylor0 e h p
  | 1 => exact taylor1 e h p
  | _+2 => exact taylor2 e h p

def hstep (f : Pol) (r : Nat) (inv : Int) (N : Nat) (e : Env Int) : Env Int :=
  e.sh r ((N:Int) * (-(exdiv (evP intCR e f) N) * inv))

theorem hensel_step (f : Pol) (r : Nat) (inv : Int) {N q N' : Nat} (hN0 : 0 < N) (hqN : N = N' * q)
    (e : Env Int) (hN : Cg N (evP intCR e f) 0) (hd : Cg q (evP intCR e (dP r f) * inv) 1) :
    Cg (N * q) (evP intCR (hstep f r inv N e) f) 0 := by
  show Cg (N * q) (evP intCR (e.sh r ((N:Int) * (-(exdiv (evP intCR e f) N) * inv))) f) 0
  have ha := exdiv_spec hN0 hN
  generalize exdiv (evP intCR e f) N = a at ha
  obtain ⟨w, hw⟩ := taylor e r ((N:Int) * (-a * inv)) f
  obtain ⟨s, hs⟩ := hd
  have hq : ((N : Nat) : Int) = (q : Int) * (N' : Int) := by
    rw [hqN]; exact zmul_comm (N' : Int) (q : Int)
  refine ⟨-a * s + (N' : Int) * (-a * inv) * (-a * inv) * w, ?_⟩
  show evP intCR (e.sh r ((N:Int) * (-a * inv))) f - 0 = ((N * q : Nat) : Int) * _
  show _ = (N:Int) * (q:Int) * _
  generalize evP intCR (e.sh r ((N:Int) * (-a * inv))) f = F' at hw ⊢
  generalize evP intCR e f = F at hw ha
  generalize evP intCR e (dP r f) = d at hw hs
  generalize (N : Int) = n at hw ha hq ⊢
  exact lc4 hw ha hs hq 1 (1 + 0 * n) (-(n * a)) (n * (-a * inv) * (-a * inv) * w)
    (ringE (env [F', F, n, a, inv, d, w, (q:Int), s, (N':Int)])
      (.sub (.sub (.v 0) (.c 0)) (.mul (.mul (.v 2) (.v 7)) (.add (.mul (.neg (.v 3)) (.v 8))
        (.mul (.mul (.mul (.v 9) (.mul (.neg (.v 3)) (.v 4))) (.mul (.neg (.v 3)) (.v 4))) (.v 6)))))
      (.add (.add (.add (.mul (.c 1) (.sub (.v 0) (.add (.add (.v 1) (.mul (.mul (.v 2) (.mul (.neg (.v 3)) (.v 4))) (.v 5)))
            (.mul (.mul (.mul (.v 2) (.mul (.neg (.v 3)) (.v 4))) (.mul (.v 2) (.mul (.neg (.v 3)) (.v 4)))) (.v 6)))))
          (.mul (.add (.c 1) (.mul (.c 0) (.v 2))) (.sub (.v 1) (.mul (.v 2) (.v 3)))))
          (.mul (.neg (.mul (.v 2) (.v 3))) (.sub (.sub (.mul (.v 5) (.v 4)) (.c 1)) (.mul (.v 7) (.v 8)))))
        (.mul (.mul (.mul (.mul (.v 2) (.mul (.neg (.v 3)) (.v 4))) (.mul (.neg (.v 3)) (.v 4))) (.v 6))
          (.sub (.v 2) (.mul (.v 7) (.v 9))))) rfl)

def hseq (f : Pol) (r : Nat) (inv : Int) (q : Nat) (e0 : Env Int) : Nat → Env Int
  | 0 => e0
  | k+1 => hstep f r inv (q ^ (k+1)) (hseq f r inv q e0 k)

theorem pow_pos' {q : Nat} (hq : 0 < q) : ∀ k, 0 < q ^ k
  | 0 => Nat.succ_pos 0
  | k+1 => Nat.mul_pos (pow_pos' hq k) hq

theorem hseq_spec (f : Pol) (r : Nat) (inv : Int) {q : Nat} (hq : 0 < q) (e0 : Env Int)
    (h0 : Cg q (evP intCR e0 f) 0) (hd : Cg q (evP intCR e0 (dP r f) * inv) 1) :
    ∀ k, Cg (q ^ (k+1)) (evP intCR (hseq f r inv q e0 k) f) 0 ∧ CgE q (hseq f r inv q e0 k) e0 ∧
      CgE (q ^ (k+1)) (hseq f r inv q e0 (k+1)) (hseq f r inv q e0 k)
  | 0 => by
    have hc : CgE (q ^ 1) (hseq f r inv q e0 1) e0 := CgE.sh _ e0 r _
    refine ⟨?_, CgE.refl q e0, hc⟩
    show Cg (1 * q) _ 0
    rw [Nat.one_mul]; exact h0
  | k+1 => by
    obtain ⟨ih1, ih2, ih3⟩ := hseq_spec f r inv hq e0 h0 hd k
    have hcg : CgE q (hseq f r inv q e0 (k+1)) e0 := by
      have c1 : CgE q (hseq f r inv q e0 (k+1)) (hseq f r inv q e0 k) := by
        exact CgE.weaken_r (N := q ^ k) ih3
      exact CgE.trans c1 ih2
    have hf : Cg (q ^ (k+1+1)) (evP intCR (hseq f r inv q e0 (k+1)) f) 0 := by
      show Cg (q ^ (k+1) * q) (evP intCR (hstep f r inv (q ^ (k+1)) (hseq f r inv q e0 k)) f) 0
      exact hensel_step f r inv (N' := q ^ k) (pow_pos' hq _) rfl _ ih1
        (Cg.trans (Cg.mul (evP_cg ih2 (dP r f)) (Cg.refl q inv)) hd)
    exact ⟨hf, hcg, CgE.sh _ _ r _⟩

end LiftP
