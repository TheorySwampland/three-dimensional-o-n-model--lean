module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Bayes
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.FunProp

/-! Differentiation of a Lipschitz potential integrated along random straight
segments. Only the position at the differentiation time needs a density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open MeasureTheory Set Filter
open scoped NNReal Topology

variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ι → ℝ} {φ : (ι → ℝ) → ℝ} {K : ℝ≥0}
local notation "E" => (ι → ℝ)

theorem integrable_lipschitz_comp [IsFiniteMeasure μ] (hφ : LipschitzWith K φ)
    (hi : Integrable X μ) : Integrable (fun ω => φ (X ω)) μ := by
  refine ((hi.norm.const_mul (K : ℝ)).add (integrable_const ‖φ 0‖)).mono'
    (hφ.continuous.comp_aestronglyMeasurable hi.aestronglyMeasurable)
    (ae_of_all _ fun ω => ?_)
  have hh := hφ.norm_sub_le (X ω) 0
  rw [sub_zero] at hh
  exact (norm_le_norm_sub_add (φ (X ω)) (φ 0)).trans (add_le_add_left hh _)

theorem measurable_variation (φ : E → ℝ) (hX : Measurable X) (hY : Measurable Y) :
    Measurable fun ω => fderiv ℝ φ (X ω) (Y ω) := by
  have hh := ContinuousLinearMap.measurable_apply₂.comp
    (((measurable_fderiv ℝ φ).comp hX).prodMk hY)
  exact hh

theorem variation_lipschitz (hφ : LipschitzWith K φ) (x y : E) (s : ℝ) :
    LipschitzWith (Real.nnabs (K * ‖y‖)) fun t : ℝ => φ (x + (t - s) • y) := by
  refine LipschitzWith.of_dist_le_mul fun t u => ?_
  refine (hφ.dist_le_mul _ _).trans ?_
  rw [Real.coe_nnabs, abs_of_nonneg (mul_nonneg K.coe_nonneg (norm_nonneg y)),
    dist_add_left, dist_eq_norm, ← sub_smul, sub_sub_sub_cancel_right, norm_smul, dist_eq_norm,
    mul_assoc, mul_comm ‖y‖]

theorem variation_deriv {x : E} (h : DifferentiableAt ℝ φ x) (y : E) (s : ℝ) :
    HasDerivAt (fun t => φ (x + (t - s) • y)) (fderiv ℝ φ x y) s := by
  have hd : HasDerivAt (fun t => x + (t - s) • y) y s := by
    simpa only [one_smul] using
      (((hasDerivAt_id' s).sub_const s).smul_const y).const_add x
  refine HasFDerivAt.comp_hasDerivAt s ?_ hd
  simpa only [sub_self, zero_smul, add_zero] using h.hasFDerivAt

theorem hasDerivAt_integral_variation [IsFiniteMeasure μ] (hφ : LipschitzWith K φ)
    (hX : Measurable X) (hY : Measurable Y) (hi : Integrable X μ) (hj : Integrable Y μ)
    (hac : μ.map X ≪ volume) (s : ℝ) :
    Integrable (fun ω => fderiv ℝ φ (X ω) (Y ω)) μ ∧
    HasDerivAt (fun t => ∫ ω, φ (X ω + (t - s) • Y ω) ∂μ)
      (∫ ω, fderiv ℝ φ (X ω) (Y ω) ∂μ) s := by
  have hd : ∀ᵐ ω ∂μ, DifferentiableAt ℝ φ (X ω) :=
    ae_of_ae_map hX.aemeasurable (hac.ae_le hφ.ae_differentiableAt)
  refine hasDerivAt_integral_of_dominated_loc_of_lip (s := univ)
    (bound := fun ω => (K : ℝ) * ‖Y ω‖)
    (F := fun t ω => φ (X ω + (t - s) • Y ω))
    (F' := fun ω => fderiv ℝ φ (X ω) (Y ω))
    univ_mem (Eventually.of_forall fun t => ?_) ?_
    (measurable_variation φ hX hY).aestronglyMeasurable
    (ae_of_all _ fun ω => (variation_lipschitz hφ (X ω) (Y ω) s).lipschitzOnWith)
    (hj.norm.const_mul _) (hd.mono fun ω h => variation_deriv h (Y ω) s)
  · exact (hφ.continuous.measurable.comp
      (show Measurable (fun ω => X ω + (t - s) • Y ω) by fun_prop)).aestronglyMeasurable
  · simpa only [sub_self, zero_smul, add_zero] using integrable_lipschitz_comp hφ hi

/-- At positive scale every reading has a density, even if the hidden sample is singular. -/
theorem hasDerivAt_integral_read_variation [IsProbabilityMeasure μ] {σ : ℝ}
    {Y : Ω × E → E} (hφ : LipschitzWith K φ) (hX : Measurable X) (hY : Measurable Y)
    (hi : Integrable X μ) (hj : Integrable Y (μ.prod (noise ι))) (hσ : 0 < σ) (s : ℝ) :
    Integrable (fun ω => fderiv ℝ φ (read X σ ω) (Y ω)) (μ.prod (noise ι)) ∧
    HasDerivAt (fun t => ∫ ω, φ (read X σ ω + (t - s) • Y ω) ∂μ.prod (noise ι))
      (∫ ω, fderiv ℝ φ (read X σ ω) (Y ω) ∂μ.prod (noise ι)) s :=
  hasDerivAt_integral_variation hφ (measurable_read hX σ) hY (integrable_read hi σ) hj
    (observed_ac μ hX hσ) s

/-- Conditional form of the derivative. The direction may depend on the hidden sample
and on the reading. Only its posterior mean affects the derivative after averaging. -/
theorem hasDerivAt_integral_post_variation [IsProbabilityMeasure μ] {σ : ℝ}
    {V : Ω × E → E} (hφ : LipschitzWith K φ) (hX : Measurable X) (hV : Measurable V)
    (hi : Integrable X μ)
    (hj : Integrable (fun u => V (u.1, read X σ u)) (μ.prod (noise ι)))
    (hv : ∀ z, Integrable (fun ω => V (ω, z)) (post μ X σ z)) (hσ : 0 < σ) (s : ℝ) :
    Integrable (fun z => fderiv ℝ φ z (∫ ω, V (ω, z) ∂post μ X σ z)) (observed μ X σ) ∧
    HasDerivAt (fun t =>
      ∫ u, φ (read X σ u + (t - s) • V (u.1, read X σ u)) ∂μ.prod (noise ι))
      (∫ z, fderiv ℝ φ z (∫ ω, V (ω, z) ∂post μ X σ z) ∂observed μ X σ) s := by
  have hm := hV.comp (measurable_fst.prodMk (measurable_read hX σ))
  obtain ⟨hJ, hD⟩ := hasDerivAt_integral_read_variation hφ hX hm hi hj hσ s
  have hf := measurable_variation φ (measurable_snd (α := Ω)) hV
  have h1 := integrable_integral_post hX hσ hf hJ
  have h2 := integral_read_eq_integral_post hX hσ hf hJ
  have he (z : E) : (∫ ω, fderiv ℝ φ z (V (ω, z)) ∂post μ X σ z) =
      fderiv ℝ φ z (∫ ω, V (ω, z) ∂post μ X σ z) :=
    (fderiv ℝ φ z).integral_comp_comm (hv z)
  simp only [he] at h1 h2
  exact ⟨h1, hD.congr_deriv h2⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
