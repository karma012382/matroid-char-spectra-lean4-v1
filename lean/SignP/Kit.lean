import SignP.Chi
set_option genInjectivity false
set_option genCtorIdx false
namespace SignP
open LiftP DesignKit

def Witness (p q : Nat) {n : Nat} (M : Mat3 n) : Prop := Simple M ∧ Orientable M ∧ CharOnly p q M

theorem ne_of {C : Cfg} (i j k : Nat) (h : nonT C i j k = true) : ∃ x y z, cfgB C x y z := by
  have t := nonT_iff.1 h
  exact ⟨⟨i, t.1.1⟩, ⟨j, t.1.2.1⟩, ⟨k, t.1.2.2.1⟩, t⟩

theorem kit {C : Cfg} {p q : Nat} {K : Type} {F : DField K} {P : Nat → V3 K} (hP : SRK F C P) (hq : HasCard K q)
    (h0 : F.ofInt p = F.zero) {s : WCert} (hs : s.ok C p = true) {T : Nat} (ha : altB C T = true) (hg : gpB C.n T = true)
    (hm : simpB C = true) (hr : ∃ (K : Type) (F : DField K) (P : Nat → V3 K), SRK F C P) (hne : ∃ x y z, cfgB C x y z) :
    Witness p q (cfgM C hr hne) := by
  refine ⟨simpB_sound hm, ⟨_, chiB_sound ha hg _ (fun _ _ _ => Iff.rfl)⟩, fun K F h => ?_, K, F, hq, h0, fun x => P x.val, cfg_rep hP⟩
  obtain ⟨v, hv⟩ := h
  obtain ⟨P, hP⟩ := srk_of_rep hv
  exact WCert.sound F hs hP

end SignP
