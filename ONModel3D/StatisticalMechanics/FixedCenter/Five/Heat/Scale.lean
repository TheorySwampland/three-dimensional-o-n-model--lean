module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Variation
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The first variation with respect to the standard deviation is the derivative
of the test against the negative score, multiplied by the standard deviation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

variable {ι : Type} [Fintype ι] {σ : ℝ} {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ]
local notation "E" => (ι → ℝ)

theorem mean_noise_eq_score (hi : Integrable id μ) (hσ : 0 < σ) (z : E) :
    (∫ x, σ⁻¹ • (z - x) ∂post μ id σ z) = (-σ) • score μ σ z := by
  have := probability_post μ measurable_id hσ z
  have hv : Integrable (fun x => σ⁻¹ • (z - x)) (post μ id σ z) :=
    ((integrable_const z).sub (integrable_post_table measurable_id hσ z hi)).smul σ⁻¹
  ext i
  rw [eval_integral (fun j => hv.eval j), Pi.smul_apply, smul_eq_mul, score,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  field_simp
  ring

theorem hasDerivAt_heat {φ : E → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (hi : Integrable id μ) (hσ : 0 < σ) :
    Integrable (fun z => fderiv ℝ φ z ((-σ) • score μ σ z)) (observed μ id σ) ∧
    HasDerivAt (fun t => ∫ z, φ z ∂observed μ id t)
      (∫ z, fderiv ℝ φ z ((-σ) • score μ σ z) ∂observed μ id σ) σ := by
  let V : E × E → E := fun u => σ⁻¹ • (u.2 - u.1)
  have hm : Measurable V := by unfold V; fun_prop
  have he (u : E × E) : V (u.1, read id σ u) = u.2 := by
    simp only [V, read, id_eq, add_sub_cancel_left, inv_smul_smul₀ hσ.ne']
  have hj : Integrable (fun u => V (u.1, read id σ u)) (μ.prod (noise ι)) := by
    simp only [he]
    exact (integrable_noise ι).comp_snd μ
  have hv (z : E) : Integrable (fun x => V (x, z)) (post μ id σ z) := by
    have := probability_post μ measurable_id hσ z
    exact ((integrable_const z).sub (integrable_post_table measurable_id hσ z hi)).smul σ⁻¹
  obtain ⟨hi', hd⟩ := hasDerivAt_integral_post_variation hφ measurable_id hm hi hj hv hσ σ
  have hz (z : E) : (∫ x, V (x, z) ∂post μ id σ z) = (-σ) • score μ σ z :=
    mean_noise_eq_score hi hσ z
  simp only [hz, he] at hi' hd
  refine ⟨hi', ?_⟩
  have h (t : ℝ) : (∫ z, φ z ∂observed μ id t) =
      ∫ u, φ (read id σ u + (t - σ) • u.2) ∂μ.prod (noise ι) := by
    rw [observed, integral_map (measurable_read measurable_id t).aemeasurable
      hφ.continuous.aestronglyMeasurable]
    simp only [read, id_eq, add_assoc, ← add_smul, add_sub_cancel]
  simp only [h]
  exact hd

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
