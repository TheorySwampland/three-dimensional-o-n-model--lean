module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Curved
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Iteration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Two applications of the wall argument, first at an affine edge and
then with the resulting estimate on the adjacent affine sections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump Rim.Move

variable {S : Finset Sweep.Site → ℝ} {D b α : ℝ}

theorem two_shoulders (hs : StripEntropy S b) (he : ExteriorMonotone S)
    (ht : TranslationInvariant S) (hf : Inner.FlipInvariant S)
    (hd : Allowance S D) (hD : 0 ≤ D)
    (hα : 0 < α) (hu : α ≤ 1) (hg : Rim.Rate.Power (Rim.G S) (1/8) α) :
    Estimate S .affine (α/4) ∧ Estimate S .curved (α/32) := by
  have ha := affine hs.submod he ht hg
  have ht₁ := of_tip hs.submod he ht hf hd hD hα hg ⟨hα,hu⟩ ha
  have ht₂ := curved hs he (by positivity : 0 < α/4) ht₁
  refine ⟨ht₁,?_⟩
  rw [show α/32 = α/4/2/4 by ring]
  exact of_tip hs.submod he ht hf hd hD hα hg ⟨by positivity,by linarith only [hu]⟩ ht₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder
end
