module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Canonical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Closure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Tensor.Residual
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Annulus.Average
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Elimination
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! A common lattice calibration from the two observation estimates.
The positive shear is read before imposing the endpoint test. The
cell response does not depend on the continuum stress representative. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian MeasureTheory Filter QFTInfra.Field.CorrelationFunction
open Equator.Window Displacement Gap.Tower.Charge
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}

/-- The continuum construction requires the averaged shell bound
alone, without a prediction estimate on a punctured box. -/
theorem continuum_of_average (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ha : Ramp.Shell.Average ν) :
    let B := shearValue K Δ
    0 < B ∧ IsConformalStressTensor μ K Δ B (Multiple.kernel ν z Δ B)
      (magneticInsertion K Δ B) :=
  Shear.Net.Law.tensor_of_average hν hS h Current.bounded_twist ha

/-- For each sufficiently large pair of fixed radii, a single
calibration and its two limiting factors work for every realization
of the continuum stress tensor of the given magnetic law. -/
theorem calibrations_of_average (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ha : Ramp.Shell.Average ν)
    (hs : NineStep hν)
    (he : 0 < shearValue K Δ → ∀ c, EndpointCondition ν z c Δ (shearValue K Δ)) :
    ∃ R₀ : ℕ+, ∀ base : Part → ℕ+, (∀ c, R₀ ≤ base c) →
      ∃ (D : Calibration) (l : Part → ℝ), D.base = base ∧
        ∀ B G T, IsConformalStressTensor μ K Δ B G T →
          IsLatticeStressTensor ν S z μ K Δ B G T D ∧
            HasConstantNormalization ν S z Δ B G T D l := by
  have ht := Current.bounded_twist
  have hb := (continuum_of_average hν hS h ha).1
  have hp := hs.single_of_twist ht
  have hc : MagneticComparison ν z K Δ :=
    ⟨fun c => EndpointCondition.closedAt (he hb c) hν hS h ht hb.ne' (Shear.square_tendsto hν hS h) hp,
      Gap.Visitor.visible hν hS h ht hp hb.ne'⟩
  obtain ⟨Q,hQ⟩ := Response.Root.cell_of_average hν ht hS h hp ha
  exact hc.realizations hν hS h ht hQ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
