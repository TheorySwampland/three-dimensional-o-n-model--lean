module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Entropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A trial replaces the current observation by a choice between a magnetic
reading and its parent wall. The two probabilities sum to one, so revealing a
common panel costs just its conditional information after the current observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

open UniqueCFT.Entropy Finset

variable {ι : Type*} [DecidableEq ι] {H : Finset ι → ℝ}
  {P D A B X Z W E : Finset ι} {a b p e : ℝ}

/-- Compare the current observation with the two possible reports,
conditioned on precisely the same history. -/
def Comparison (H : Finset ι → ℝ) (P D A B Z : Finset ι) (p e : ℝ) : Prop :=
  cmi H P D A ≤ (1 - p) * cmi H P D B + p * cmi H P D Z + e

theorem promote (h : Submodular H) (hb : Disjoint P B) (hz : Disjoint P Z)
    (ha : a ≤ 1 - p) (hc : b ≤ p)
    (hs : cmi H P D A ≤ a * cmi H P D B + b * cmi H P D Z + e) :
    Comparison H P D A B Z p e :=
  hs.trans (add_le_add_left (add_le_add
    (mul_le_mul_of_nonneg_right ha (h.cmi_nonneg_of_disjoint hb))
    (mul_le_mul_of_nonneg_right hc (h.cmi_nonneg_of_disjoint hz))) _)

/-- The inner wall screens any current observation in its interior.
The previous records remain in the conditioning set. -/
theorem Comparison.inside (s : Comparison H P D X B Z p e)
    (h : Submodular H) (hx : Disjoint P X) (hm : cmi H P (D ∪ X) A = 0) :
    Comparison H P D A B Z p e := by
  have hi := reveal h hx A D
  rw [hm, add_zero] at hi
  exact hi.trans s

private theorem swap (H : Finset ι → ℝ) (P D A W : Finset ι) :
    cmi H P D A + cmi H P (D ∪ A) W =
      cmi H P D W + cmi H P (D ∪ W) A := by
  rw [← cmi_chain, ← cmi_chain, union_comm A W]

/-- Restoring a temporarily omitted white panel. Neither the trial
nor the wall has to be independent of this panel. -/
theorem Comparison.restore (s : Comparison H P D A B Z p e)
    (h : Submodular H) (hw : Disjoint P W) (hp : 0 ≤ p) (hu : p ≤ 1) :
    Comparison H P (D ∪ W) A B Z p (e + cmi H P (D ∪ A) W) := by
  have hb := mul_le_mul_of_nonneg_left (reveal h hw B D) (sub_nonneg.mpr hu)
  have hz := mul_le_mul_of_nonneg_left (reveal h hw Z D) hp
  unfold Comparison at *
  linarith only [s, hb, hz, swap H P D A W]

/-- Removing a common flag costs its information on the two output
branches. A flag determined by the wall is free on that branch. -/
theorem Comparison.unflag (s : Comparison H P (D ∪ E) A B Z p e)
    (h : Submodular H) (he : Disjoint P E) :
    Comparison H P D A B Z p
      (e + (1 - p) * cmi H P (D ∪ B) E + p * cmi H P (D ∪ Z) E) := by
  have hb := congrArg (fun x : ℝ => (1 - p) * x) (swap H P D B E)
  have hz := congrArg (fun x : ℝ => p * x) (swap H P D Z E)
  unfold Comparison at *
  linarith only [s, hb, hz, reveal h he A D]

/-- Resolve the flag, pass from the inner wall to the current
observation, and restore the omitted panel in this order. -/
theorem step (s : Comparison H P (D ∪ E) X B Z p e)
    (h : Submodular H) (he : Disjoint P E) (hx : Disjoint P X) (hw : Disjoint P W)
    (hp : 0 ≤ p) (hu : p ≤ 1) (hm : cmi H P (D ∪ X) A = 0)
    (hz : cmi H P (D ∪ Z) E = 0) (hb : cmi H P (D ∪ B) E ≤ b) :
    Comparison H P (D ∪ W) A B Z p
      (e + (1 - p) * b + cmi H P (D ∪ A) W) := by
  have hr := ((s.unflag h he).inside h hx hm).restore h hw hp hu
  rw [hz, mul_zero, add_zero] at hr
  exact le_trans hr (add_le_add_right (add_le_add_left
    (add_le_add_right (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hu)) _) _) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
