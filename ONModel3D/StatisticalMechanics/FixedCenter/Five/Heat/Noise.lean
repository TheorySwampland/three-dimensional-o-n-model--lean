module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Least
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Gaussian
import Mathlib.Tactic.FunProp

/-! The fresh Gaussian noise is independent of the original velocity. Keeping
them paired avoids a loss of exponents from a higher-moment estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open MeasureTheory ProbabilityTheory Set

variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W v : Ω → ι → ℝ} {σ L : ℝ}
local notation "E" => (ι → ℝ)

theorem integrable_noise_sq (i : ι) :
    Integrable (fun g : E => (g i)^2) (noise ι) := by
  have h : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  exact (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).integrable_comp_of_integrable
    h.integrable_sq

theorem integral_noise_sq (i : ι) :
    (∫ g : E, (g i)^2 ∂noise ι) = 1 := by
  have hm := measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i
  have h := Large.Window.integral_sq_normal
  rw [← hm.map_eq, integral_map hm.aemeasurable (by fun_prop)] at h
  exact h

theorem integrable_noise_weight (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hv : Measurable v) (hb : ∀ ω i, |v ω i| ≤ L) :
    Integrable (fun u => ∑ i, (v u.1 i)^2 * (u.2 i)^2) (μ.prod (noise ι)) :=
  integrable_finsetSum _ fun i _ =>
    (integrable_coordinate_sq μ hv hb i).mul_prod (integrable_noise_sq i)

theorem integral_noise_weight (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hv : Measurable v) (hb : ∀ ω i, |v ω i| ≤ L) :
    (∫ u, ∑ i, (v u.1 i)^2 * (u.2 i)^2 ∂μ.prod (noise ι)) =
      ∫ ω, ∑ i, (v ω i)^2 ∂μ := by
  rw [integral_finsetSum _ (fun i _ =>
    (integrable_coordinate_sq μ hv hb i).mul_prod (integrable_noise_sq i)),
    integral_finsetSum _ (fun i _ => integrable_coordinate_sq μ hv hb i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_prod_mul (fun ω => (v ω i)^2) (fun g : E => (g i)^2),
    integral_noise_sq, mul_one]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
