module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Wall
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Average
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Isotropic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume.Average
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutThreshold

/-! Haar averaging over all internal orthogonal transformations. The
finite-volume estimate uses only the spins in the free region. The
deterministic value used to fill its complement is immaterial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Haar

open MeasureTheory PhaseDiagram QuantumFieldTheory.SpinField
open Planar.Stress.Fixed (internalAverage internalAverage_dependsOn internalAverage_rotate
  integral_internalAverage)
open Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume (internal_moment)
open Synchronous (Reading E cov)
open Direction (Law moment)

/-- The scalar component of a continuous full-lattice reading. -/
def average (V : Reading) : Reading := by
  refine ⟨internalAverage V,?_⟩
  let f := fun σ : SpinConfiguration 2 => fun g : SpinGroup 2 =>
    V (rotateConfig (spinAction g) σ)
  have h : Continuous f.uncurry := V.continuous.comp ((continuous_group_config 2).comp continuous_swap)
  change Continuous (fun σ => ∫ g, f σ g ∂(uniformGroup 2).toMeasure)
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := (uniformGroup 2).toMeasure)
      h (isCompact_univ : IsCompact (Set.univ : Set (SpinGroup 2)))

theorem scalar (V : Reading) : Unit.Scalar (average V) :=
  fun U σ => internalAverage_rotate V U.symm σ

variable {V Y : Reading} {μ : Law} {S : Set Site} {Λ : Finset Site}

theorem depends (hV : DependsOn V S) : DependsOn (average V) S :=
  internalAverage_dependsOn hV

theorem mean_eq (hμ : IsIsotropic μ) (V : Reading) : E μ (average V) = E μ V := by
  have he (g : SpinGroup 2) :
      (∫ σ, V (rotateConfig (spinAction g) σ) ∂μ.toMeasure) = E μ V := by
    have hr := Critical.spinSymmetric_of_isotropic hμ (spinAction g)
    change (∫ σ, V (Critical.rotate (spinAction g) σ) ∂μ.toMeasure) = _
    rw [← integral_map hr.aemeasurable V.continuous.aestronglyMeasurable,hr.map_eq]
    rfl
  change (∫ σ, internalAverage V σ ∂μ.toMeasure) = _
  rw [integral_internalAverage (.of_continuous V.continuous)]
  simp only [he,integral_const,probReal_univ,one_smul]

theorem mul_scalar (V : Reading) (hY : Unit.Scalar Y) : average (V * Y) = average V * Y := by
  ext σ
  have he (g : SpinGroup 2) : Y (rotateConfig (spinAction g) σ) = Y σ :=
    hY (spinAction g).symm σ
  change (∫ g, V (rotateConfig (spinAction g) σ) * Y (rotateConfig (spinAction g) σ)
    ∂(uniformGroup 2).toMeasure) = _
  simp only [he,integral_mul_const]
  rfl

theorem cov_eq (hμ : IsIsotropic μ) (V : Reading) (hY : Unit.Scalar Y) :
    cov μ V Y = cov μ (average V) Y := by
  rw [cov,cov,← mul_scalar V hY,mean_eq hμ,mean_eq hμ]

theorem moment_le (β : ℝ) {p : ℕ} (hp : 1 ≤ p) (hV : DependsOn V (Λ : Set Site)) :
    moment (XY.freeLaw β Λ) p (average V) ≤ moment (XY.freeLaw β Λ) p V :=
  (internal_moment β Λ hp V.continuous hV).2

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Haar
end
