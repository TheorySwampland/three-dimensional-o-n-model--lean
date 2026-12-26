module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Posterior.Endpoint
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Posterior.Slice
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Convolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The expected logarithmic slope in a box is the limit of the negative boundary
flux. The derivative of the concave cutoff also tests the order of two laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open MeasureTheory Transport Set Filter Function
open scoped Topology

variable {ι : Type} [Fintype ι]
local notation "E" => (ι → ℝ)
variable {d : ι → ℝ} {p : (ι → ℝ) → ℝ} {μ : Measure (ι → ℝ)} {S : (ι → ℝ) → ι → ℝ}

theorem ae_inside (hp : HasDensity (Icc 0 d) p μ) (i : ι) :
    ∀ᵐ x ∂μ, x i ∈ Ioo 0 (d i) := by
  have he : (univ.pi fun j => Ioo ((0 : E) j) (d j)) =ᵐ[μ] Icc 0 d :=
    hp.absolutelyContinuous.ae_le Measure.univ_pi_Ioo_ae_eq_Icc
  filter_upwards [he, hp.ae_mem measurableSet_Icc] with x hx h
  exact (show x ∈ univ.pi fun j => Ioo ((0 : E) j) (d j) from hx.mpr h)
    i (mem_univ _)

variable [IsFiniteMeasure μ]

theorem integrable_on_box (hp : HasDensity (Icc 0 d) p μ) {f : E → ℝ}
    (hf : ContinuousOn f (Icc 0 d)) : Integrable f μ := by
  have hi := hf.integrableOn_compact (μ := μ) isCompact_Icc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (hp.ae_mem measurableSet_Icc)] at hi

theorem tendsto_integral_weight (hp : HasDensity (Icc 0 d) p μ) (i : ι) {f : E → ℝ}
    (hf : ContinuousOn f (Icc 0 d)) :
    Tendsto (fun n => ∫ x, f x * interiorWeight (d i) n (x i) ∂μ)
      atTop (𝓝 (∫ x, f x ∂μ)) := by
  have hi := integrable_on_box hp hf
  refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
    (fun n => (integrable_on_box hp (hf.mul
      (((continuous_interiorWeight _ n).comp (continuous_apply i)).continuousOn))).aestronglyMeasurable)
    hi.norm (fun n => ?_) ?_
  · filter_upwards [hp.ae_mem measurableSet_Icc] with x hx
    have h := interiorWeight_mem (show x i ∈ Icc 0 (d i) from ⟨hx.1 i, hx.2 i⟩) n
    rw [norm_mul, Real.norm_eq_abs (interiorWeight _ _ _), abs_of_nonneg h.1]
    exact mul_le_of_le_one_right (norm_nonneg _) h.2
  · filter_upwards [ae_inside hp i] with x hx
    simpa only [mul_one] using (tendsto_interiorWeight hx).const_mul (f x)

variable [DecidableEq ι]

theorem integral_slope_weight (hd : ∀ i, 0 < d i) (hp : HasDensity (Icc 0 d) p μ)
    (hs : LogSlope d p S) (i : ι) (n : ℕ) :
    (∫ x, S x i * interiorWeight (d i) n (x i) ∂μ) =
      -(∫ x, boundaryFlux (d i) n (x i) ∂μ) := by
  let W (x : E) := interiorWeight (d i) n (x i)
  let V (x : E) := boundaryFlux (d i) n (x i)
  have hw : Continuous W := (continuous_interiorWeight _ n).comp (continuous_apply i)
  have hv : Continuous V := (continuous_boundaryFlux _ n).comp (continuous_apply i)
  have hc : ContinuousOn (fun x => S x i) (Icc 0 d) := (continuous_apply i).comp_continuousOn hs.cont
  have hu : ContinuousOn (fun x => S x i * W x) (Icc 0 d) := hc.mul hw.continuousOn
  rw [eq_neg_iff_add_eq_zero, ← integral_add (integrable_on_box hp hu)
    (integrable_on_box hp hv.continuousOn), integral_eq_density measurableSet_Icc hp]
  refine integral_box_derivative hd i (hp.continuousOn.mul hw.continuousOn)
    (hp.continuousOn.mul (hu.add hv.continuousOn)) (fun x hx => ?_) (fun x hx => ?_)
    (fun x hx => ?_)
  · have h := (hs.deriv x hx i).fun_mul
      ((hasDerivAt_interiorWeight (d i) n (x i)).hasDerivWithinAt)
    simp only [W, V, Pi.mul_apply, update_self]
    exact h.congr_deriv (by rw [update_eq_self]; ring)
  · simp [W, interiorWeight, hx]
  · simp [W, interiorWeight, hx]

theorem tendsto_boundaryFlux (hd : ∀ i, 0 < d i) (hp : HasDensity (Icc 0 d) p μ)
    (hs : LogSlope d p S) (i : ι) :
    Tendsto (fun n => -(∫ x, boundaryFlux (d i) n (x i) ∂μ))
      atTop (𝓝 (∫ x, S x i ∂μ)) :=
  (tendsto_integral_weight hp i ((continuous_apply i).comp_continuousOn hs.cont)).congr
    (integral_slope_weight hd hp hs i)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
