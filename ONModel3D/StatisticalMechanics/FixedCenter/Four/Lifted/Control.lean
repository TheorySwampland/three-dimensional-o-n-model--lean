module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Lifted.Limit
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint.Whole

/-! At any intermediate reading the same Gaussian cost bound applies.
The tilted products with the observed gain are integrable on both spaces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Lifted

open Finset MeasureTheory PhaseDiagram Four.Stream
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ B : ℝ}

variable [Fintype V] [Fintype E] (G : Graph N V E) (t : E → ℝ)

omit [Fintype V] [Fintype E] in
theorem half_field (ht : ∀ e, |2*t e| ≤ 1) : ∀ e, |t e| ≤ 1 := by
  intro e
  have h := ht e
  rw [abs_mul, abs_of_pos zero_lt_two] at h
  linarith

theorem integrable_gain_product (ht : ∀ e, |2*t e| ≤ 1) (hs : 0 < s)
    (hb : Endpoint.cost 1 * s ≤ 1/(16*G.β)) :
    Integrable (fun x => Real.exp (G.gain t s x) * G.gain t s x) (G.snap s) := by
  have h := measurable_gain G t hs
  have hi := integrable_gain_sq G t hs (Endpoint.integrable_sceneBoost G ht hs hb)
  exact integrable_score_mul h.exp h (fun _ => (Real.exp_pos _).le) (gain_nonneg G t hs) hi hi

theorem integrable_record_product (ht : ∀ e, |2*t e| ≤ 1) (hΔ : 0 < Δ)
    (hb : Endpoint.cost 1 * (m*Δ) ≤ 1/(16*G.β)) (j : Fin m) :
    Integrable (fun ω => G.ratio Δ t (G.path Δ ω) * G.gain t (Polar.time Δ j) (now ω (j.val+1)))
      (G.law m Δ) := by
  have hs := Convert.time_pos hΔ j
  have he := Convert.now_preserving G hΔ j
  have hib := Endpoint.integrable_boost G ht hΔ hb
  have hsb := Endpoint.integrable_sceneBoost G ht hs (Endpoint.time_small zero_le_one hΔ hb j)
  exact integrable_score_mul ((measurable_ratio G t m Δ).comp (Convert.continuous_path G m Δ).measurable)
    ((measurable_gain G t hs).comp he.measurable) (fun _ => (ratio_pos G t hΔ _).le)
    (fun _ => gain_nonneg G t hs _) (integrable_ratio_sq G t hΔ hib)
    (he.integrable_comp_of_integrable (integrable_gain_sq G t hs hsb))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Lifted
end
