module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Field.Plane
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Cut.Vanish
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Spike.Weight
import Mathlib.Tactic.Ring

/-! Expand the square mean of a smooth sum in the free state into
a weighted sum of covariances indexed by two choices of shifts. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact

open MeasureTheory Finset StatisticalMechanics NonGaussian
open Pinned (cellAt place_mem)
open Pinned.Slab (move)
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

private theorem blurred_quad (hν : IsFreeBoundaryState betaChi ν) (n m : ℕ) (σ : Ω) :
    blurred ν n m σ = ∑ i : Quad n, (((box n).card:ℝ)^3)⁻¹ *
      signal ν m (move (cellAt m (place i)) σ) := by
  rw [blurred,Pinned.smooth_sum hν]
  rw [← sum_fiberwise_of_maps_to (t := box (4*n)) (g := place) fun i _ => place_mem i]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2],sum_const,nsmul_eq_mul,Pinned.weight,signal_apply]
  change _ * centred ν m (move (cellAt m e) σ) = _
  ring

/-- The square mean is the autocorrelation of the smoothing weights
paired with the covariances. -/
theorem blurred_square (hν : IsFreeBoundaryState betaChi ν) (n m : ℕ) :
    (∫ σ, blurred ν n m σ ^ 2 ∂ν.toMeasure) =
      ∑ i : Quad n, ∑ j : Quad n, (((box n).card:ℝ)^6)⁻¹ * lag ν m (place j - place i) := by
  let X (i : Quad n) := (signal ν m).comp (move (cellAt m (place i)))
  let c := (((box n).card:ℝ)^6)⁻¹
  have hp (i j : Quad n) : (∫ σ, X i σ * X j σ ∂ν.toMeasure) = lag ν m (place j - place i) := by
    rw [lag_overlap]
    have h : node (2*m+1) 0 (place j - place i) = cellAt m (place j) - cellAt m (place i) := by
      change cellAt m (place j - place i) = _
      funext u
      simp only [Pinned.cellAt_apply,Pi.sub_apply,mul_sub]
    rw [h]
    exact Pinned.overlap_pair hν (signal ν m) _ _
  have hi (i j : Quad n) : Integrable (fun σ => c*(X i σ * X j σ)) ν.toMeasure :=
    ((X i * X j).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul c
  have he (σ : Ω) : blurred ν n m σ ^ 2 = ∑ i : Quad n, ∑ j : Quad n, c*(X i σ * X j σ) := by
    rw [blurred_quad hν,sq,sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    change (((box n).card:ℝ)^3)⁻¹ * X i σ * ((((box n).card:ℝ)^3)⁻¹ * X j σ) = _
    simp only [c,← inv_pow]
    ring
  simp only [he]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  exact sum_congr rfl fun j _ => by rw [integral_const_mul,hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact
end
