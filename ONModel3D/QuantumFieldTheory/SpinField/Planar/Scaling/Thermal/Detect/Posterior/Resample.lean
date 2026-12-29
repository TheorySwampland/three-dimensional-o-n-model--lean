module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Box.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Resample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Posterior.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Record.Update
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Packing
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

/-!
# Separate prediction inside the larger free box
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Posterior

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Posterior
open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal

open QFTInfra.LatticeMaximalCorrelation (shift)
open StatisticalMechanics (move mem_move)

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s k : ℕ}
  {X Y H : Observable} {A B C K p : ℝ}

open StatisticalMechanics (neighborhood)
open StatisticalMechanics.PhaseDiagram.XY.Current.Packing (neighborhood_move_subset)

variable {x y : Site} {b R : ℕ}

theorem resample (hr : 0 < r) (hR : 2*r ≤ R) (hx : x ∈ box R)
    (hd : 16*(r:ℝ) < dist x y) (hX : Local r X) (hY : Local r Y) :
    (∫ ω, shift x X ω * shift y Y ω ∂(freeCube β R).toMeasure) =
      ∫ ω, shift x (Report.wall β r X) ω * shift y Y ω ∂(freeCube β R).toMeasure := by
  have hu := Gap.Report.integral_free_update (β := β) (neighborhood_shift hr hR hx)
    (hX.bounded.translate x) (hY.bounded.translate y) (remote hd hY)
  have he : shift x (Report.wall β r X) = gibbsAverage β (move x (box (r-1))) (shift x X) :=
    gibbsAverage_shift hX.bounded.1 x _
  rw [he]
  exact hu

theorem Costs.predictions [Coupling β] (h : Costs β b C A) (hr : b ≤ r) (hR : 2*r ≤ R)
    (hx : x ∈ box R) (hy : y ∈ box R) (hd : 16*(r:ℝ) < dist x y)
    (hX : Local r X) (hY : Local r Y) :
    |∫ ω, shift x X ω * shift y Y ω ∂(freeCube β R).toMeasure| ≤
      C^2 * (prediction β X r * prediction β Y r) := by
  have ht : 0 < r := lt_of_lt_of_le (by decide : 0 < 2) (h.lower.trans hr)
  rw [resample ht hR hx hd hX hY]
  simp_rw [mul_comm (shift x (Report.wall β r X) _) (shift y Y _)]
  rw [resample ht hR hy (by rw [dist_comm]; exact hd) hY ((Local.wall hX) ht)]
  refine (abs_integral_le_integral_abs).trans ?_
  simp_rw [abs_mul, mul_comm |shift y (Report.wall β r Y) _| |shift x (Report.wall β r X) _|]
  rw [prediction_wall hX.bounded.1, prediction_wall hY.bounded.1]
  exact h.two hr hR hx hy hd ((Local.wall hX) ht) ((Local.wall hY) ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Posterior
end
