module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Contact.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Separated

/-! The fourth-order test of os/gaussian.md. A repeated nonnegative
window first yields a separated witness. Analyticity then gives strict
negativity for every quartet on this very mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick

open Critical MeasureTheory QFTInfra.WightmanAxiom

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {F : Spacing → SpinConfiguration 2 → Field 2} {a : ℕ → Spacing}
  {μ : FieldLaw 2} {S : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

/-- Propagate a strict single-window test, allowing contact mass at order two. -/
theorem negative_of_diagonal (hν : Mesh.Input ν) (hj : JointMeshLimit ν F a μ S)
    (hl : IsSpinLimit ν F a μ S W) (i : Fin 2)
    (hn : ∀ f, IsQuartet f → fourthCumulant μ (EuclideanSpace.single i 1) f ≤ 0)
    (h₀ : ∃ f : RealTest, f ≠ 0 ∧ (∀ x, 0 ≤ f x) ∧
      fourthCumulant μ (EuclideanSpace.single i 1) (fun _ => f) < 0) :
    ∀ f, IsQuartet f → fourthCumulant μ (EuclideanSpace.single i 1) f < 0 :=
  negative_of_separated hl i hn (Contact.exists_separated hν hj i hn h₀)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick
end
