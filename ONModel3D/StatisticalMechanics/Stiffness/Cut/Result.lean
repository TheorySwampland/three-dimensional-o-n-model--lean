module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Assembly
public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Input
public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Random.Result

/-! The rough cut of a macroscopic box and its derivative budget in every
ordered homogeneous phase with two equally magnetized colours,
continuity/scalar-variance/equality.md, (3) to (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut

open MeasureTheory
open Mark (Axes)
open Color (IsAligned)

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem hasRoughCut (hβ : 0 < β) (h : IsPhase β ν) (hE : IsAligned E ν) : HasRoughCut β E ν := by
  obtain ⟨w, hw, hj⟩ := Random.exists_cutLaw
  exact hasRoughCut_of_cutLaw hβ h (disintegrates hβ h hE) (signDecay hβ h hE)
    (patchBound (two_le_of_axes E) hβ h) hw hj

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut
end
