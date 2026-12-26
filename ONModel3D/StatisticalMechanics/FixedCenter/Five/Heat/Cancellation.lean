module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Drift
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Variation
import Mathlib.Tactic.FunProp

/-! Center the displacement at its posterior mean. Moving the observation by this
centered displacement has zero first variation against any Lipschitz test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open MeasureTheory ProbabilityTheory Set Transport
open scoped NNReal

variable {ι : Type} [Fintype ι] {σ L : ℝ} {c : ℝ → ℝ}
local notation "E" => (ι → ℝ)
local notation "P" => ((ι → ℝ) × (ι → ℝ))
variable {π : Measure ((ι → ℝ) × (ι → ℝ))} [IsProbabilityMeasure π]

/-- The difference between the posterior drift and the actual displacement. -/
def centered (π : Measure P) (s σ : ℝ) (u : P × E) : E :=
  drift π s σ (read (point s) σ u) - displacement u.1

theorem measurable_centered (hi : Integrable id π) (hσ : 0 < σ) (s : ℝ) :
    Measurable (centered π s σ) := by
  have hm := (continuous_drift hi hσ s).measurable.comp
    (measurable_read (continuous_point s).measurable σ)
  exact hm.sub (continuous_displacement.measurable.comp measurable_fst)

theorem integrable_centered (hi : Integrable id π) (hσ : 0 < σ) (s : ℝ) :
    Integrable (centered π s σ) (π.prod (noise ι)) := by
  have hj := (integrable_drift hi hσ s).comp_measurable
    (measurable_read (continuous_point s).measurable σ)
  exact hj.sub ((integrable_displacement hi).comp_fst (noise ι))

theorem centered_deriv {φ : E → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (hi : Integrable id π) (hσ : 0 < σ) (s : ℝ) :
    HasDerivAt (fun t => ∫ u,
      φ (read (point s) σ u + (t - s) • centered π s σ u) ∂π.prod (noise ι)) 0 s := by
  let V : P × E → E := fun u => drift π s σ u.2 - displacement u.1
  have hm : Measurable V := by
    have h := continuous_drift hi hσ s
    have h' := continuous_displacement (ι := ι)
    unfold V
    fun_prop
  have hw := (continuous_point (ι := ι) s).measurable
  have hp (z : E) := probability_post π hw hσ z
  have hV (z : E) : Integrable (fun u => V (u, z)) (post π (point s) σ z) :=
    (integrable_const (drift π s σ z)).sub (integrable_conditioned_displacement hi hσ s z)
  have hz (z : E) : (∫ u, V (u, z) ∂post π (point s) σ z) = 0 := by
    simp only [V, integral_sub (integrable_const _) (integrable_conditioned_displacement hi hσ s z),
      integral_const, probReal_univ, one_smul, drift, sub_self]
  have hd := (hasDerivAt_integral_post_variation hφ hw hm (integrable_point hi s)
    (integrable_centered hi hσ s) hV hσ s).2
  refine hd.congr_deriv ?_
  simp only [hz, map_zero, integral_zero]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
