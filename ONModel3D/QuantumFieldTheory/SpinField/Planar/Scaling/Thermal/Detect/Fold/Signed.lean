module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Fold.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Even.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Gain.Center
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence.Phase
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Spin
import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal

/-!
# Individual sign symmetries of the two real spin components
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Fold

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Fold
open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal

open Displacement.Odd

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s m : ℕ}
    {X Y : Observable}

open StatisticalMechanics.PhaseDiagram
open Critical.AxialComparison (bySign)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Mesh.Grid (centered)

theorem Internal.wall (hX : Internal X) (hm : Measurable X) (s : ℕ) :
    Internal (Report.wall β s X) := by
  intro e σ τ h
  have he : τ = rotateConfig (signs e) σ := by
    funext x
    apply Subtype.ext
    ext i
    exact (h x i).trans (signs_apply e _ _).symm
  rw [he, Report.wall, gibbsAverage_finite hm, gibbsAverage_finite hm]
  change finiteExpectation β (box (s-1)) (signs e ∘ (fun x => (σ x).val))
    (fun η => X (fillRegion _ (rotateConfig (signs e) σ) η)) = _
  rw [rotate_expectation]
  apply congrArg (finiteExpectation _ _ _)
  funext η
  rw [rotate_fill]
  exact hX e _ _ fun _ i => signs_apply e _ i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Fold
end
