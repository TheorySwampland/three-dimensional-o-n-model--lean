module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition.Wick

/-! A critical vector field and a joint reconstruction along one mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open Filter MeasureTheory
open QFTInfra.OsterwalderSchraderAxiom QFTInfra.WightmanAxiom

variable {N : ℕ+}

/-- Every component and every mixed moment use this mesh and this law.
A contribution supported only at coincidences may disappear on Wick rotation. -/
structure IsSpinLimit (ν : ProbabilityMeasure (SpinConfiguration N))
    (F : Spacing → SpinConfiguration N → Field N) (a : ℕ → Spacing)
    (μ : FieldLaw N) (S : MomentFamily N) (W : JointDistribution 2 (Fin N)) : Prop where
  mesh : Vanishing a
  convergence : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ
  nondegenerate : IsNondegenerate μ
  moments : RepresentsMoments μ S
  os : IsOSMultiplet S
  wick : IsJointWickPair S W
  wightman : IsWightmanMultiplet W
  centered : ∀ i : Fin N, W 1 (fun _ => i) = 0

/-- Every spin component creates a nonzero one-field vector in the
reconstructed theory. This is a condition on the real-time distributions. -/
def HasNonzeroTwoPoint (W : JointDistribution 2 (Fin N)) : Prop :=
  ∀ i : Fin N, W 2 (fun _ => i) ≠ 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
