module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Redundancy.Chain
import Mathlib.Tactic.Linarith

/-! Move the distant part of the conditioning rectangle to the remote
arm and add its missing top layer. The two movements can use independent
cuts in the same rectangle. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Redundancy

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Set

variable {S : Finset Sweep.Site → ℝ} {L R D T A B P Q : Set ℂ}
    (hl : Sweep.Window L) (hr : Sweep.Window R) (hd : Sweep.Window D) (ht : Sweep.Window T)
    (ha : Sweep.Window A) (hb : Sweep.Window B) (hp : Sweep.Window P) (hq : Sweep.Window Q)

variable {Y Z : Set ℂ} (hs : Submodular S)

include hs in
theorem extend {X H G F V : Set ℂ}
    (hx : Sweep.Window X) (hh : Sweep.Window H) (hg : Sweep.Window G)
    (hf : Sweep.Window F) (hv : Sweep.Window V)
    (hxv : Disjoint X V) (hxf : Disjoint X F) :
    charge S X (H ∪ F) G ≤ charge S X H (G ∪ V ∪ F) := by
  have hm := charge_nonneg (H := H) hs hx hf hxf
  have hm' := charge_nonneg (H := H ∪ F ∪ G) hs hx hv hxv
  rw [show G ∪ V ∪ F = F ∪ (G ∪ V) by grind,
    chain S hx hh hf (hg.union hv),chain S hx (hh.union hf) hg hv]
  exact (le_add_of_nonneg_right hm').trans (le_add_of_nonneg_left hm)

include hs hl hr hd ht ha hb hp hq

theorem nested
    (hsep : Disjoint (L ∪ (P ∪ A)) (R ∪ (Q ∪ B)))
    (hy : Sweep.Window Y) (hz : Sweep.Window Z) (hy' : Y ⊆ D) (hz' : Z ⊆ D)
    (hpay : Disjoint (P ∪ A) Y) (hqbz : Disjoint (Q ∪ B) Z) :
    charge S T D (L ∪ R) ≤ charge S T (D ∪ R) L + charge S T (D ∪ L) R +
      charge S L D R - charge S (L ∪ P) (D ∪ T ∪ A ∪ B) (R ∪ Q) +
      charge S (P ∪ A) (L ∪ (D \ Y) ∪ T) (R ∪ Q ∪ B ∪ Y) +
      charge S (Q ∪ B) (R ∪ (D \ Z) ∪ T) (L ∪ P ∪ A ∪ Z) := by
  have hc := bound hl hr hd ht ha hb hp hq hs hsep
  have h₁ := extend hs (hp.union ha) ((hl.union (hd.sdiff hy)).union ht) hr hy (hq.union hb)
    (hsep.mono subset_union_right subset_union_right) hpay
  have h₂ := extend hs (hq.union hb) ((hr.union (hd.sdiff hz)).union ht)
    (hl.union (hp.union ha)) hz (hl.union (hp.union ha))
    (hsep.symm.mono_left subset_union_right) hqbz
  rw [show L ∪ (D \ Y) ∪ T ∪ Y = L ∪ D ∪ T by grind,
    ← union_assoc R] at h₁
  rw [show R ∪ (D \ Z) ∪ T ∪ Z = R ∪ D ∪ T by grind,
    union_self,← union_assoc L] at h₂
  rw [← union_assoc L P A] at hc
  exact hc.trans (add_le_add (add_le_add le_rfl h₁) h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Redundancy
