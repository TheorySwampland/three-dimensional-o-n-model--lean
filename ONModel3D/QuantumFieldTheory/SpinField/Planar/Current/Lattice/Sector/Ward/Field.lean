module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Ward.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Instance

/-!
# The Ward identity in the form of the source structure
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Ward

open Critical NonGaussian Scaling MeasureTheory QFTInfra.Foundation Filter
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {F : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {a b : ℕ}
  {η : ℝ} {r h : ℕ → ℕ} {A : ℕ → ℝ}

/-- The functional of an extremal sequence satisfies the Ward identity. -/
theorem wardBound (he : Extremal ν a b η r h A) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hl : IsConformalScalingLimit ν S z μ F W K Δ) (ht : BoundedTwist) :
    WardBound (functional ν z a b r h) := by
  refine ⟨24, by norm_num, ?_⟩
  intro p H N hp hH h₁ h₂ m B w hnear hfar hside
  exact ward he hν (he.moves hν hS hl ht (bounded_bond hν ht)) hp hH h₁ h₂ hnear hfar hside

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Ward
end
