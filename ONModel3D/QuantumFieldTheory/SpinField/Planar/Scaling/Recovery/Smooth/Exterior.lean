module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Bounded

/-!
# Prediction from the whole exterior of a magnetic field

The same constant works on every cluster law and in arbitrary
magnetic units. For bounded inner and outer readings the absolute
covariance gains the square root of the radius ratio. If the outer
reading has only a second moment, its squared covariance gains
the same factor.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior

open Critical NonGaussian Scaling MeasureTheory Filter
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {μ : FieldLaw 2} {p : RealTest}

/-- No uniqueness or nondegeneracy assumption on the limiting laws. -/
theorem uniform (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : LatticeFamily, IsRawField S →
      ∀ (z : Spacing → Spacing) (a : ℕ → Spacing), Vanishing a →
      ∀ μ : FieldLaw 2, Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ) →
        Bounded μ C ∧ Second μ C := by
  obtain ⟨C,hC,hc⟩ := weak hν ht (atTop : Filter ℕ)
  refine ⟨C,hC,?_⟩
  intro S hS z a ha μ h
  have hu : Tendsto a atTop atBot := tendsto_atBot.mpr fun b =>
    (ha.eventually_le_const b.property).mono fun _ hb => hb
  have hi := (hc S hS z a hu μ h).bounded
  exact ⟨hi,hi.second⟩

theorem clusters (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : RealTest) (μ : FieldLaw 2), μ ∈ clusterLaws ν S p →
      Bounded μ C ∧ Second μ C := by
  obtain ⟨C,hC,hc⟩ := uniform hν ht
  refine ⟨C,hC,?_⟩
  rintro p μ ⟨a,ha,h⟩
  exact hc S hS (probeUnit ν S p) a ha μ h

theorem cluster (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ht : Current.BoundedTwist) (h : μ ∈ clusterLaws ν S p) :
    ∃ C : ℝ, 0 < C ∧ Bounded μ C ∧ Second μ C := by
  obtain ⟨C,hC,hc⟩ := clusters hν hS ht
  exact ⟨C,hC,hc p μ h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior
end
