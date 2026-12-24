module

public import ONModel3D.StatisticalMechanics.ExternalField.Recovery.Boundary
public import ONModel3D.StatisticalMechanics.ExternalField.Recovery.Volume

/-! The magnetization of a stationary Gibbs state in a positive field is
parallel to the field. Turn the field factor of a large cube and apply
Jensen's inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Recovery

open Filter MeasureTheory PhaseDiagram
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β h : ℝ} {e u : Spin N} {Λ : Finset Site}
  {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem tilt_mul_neg (e : Spin N) (h : ℝ) (Λ : Finset Site) :
    tilt e (-h) Λ * tilt e h Λ = 1 := by
  ext σ
  rw [ContinuousMap.mul_apply,tilt_apply,tilt_apply,← Real.exp_add,← add_mul,neg_add_cancel,
    zero_mul,Real.exp_zero]
  rfl

theorem fieldResample_ratio (β : ℝ) (e : Spin N) (h : ℝ) (Λ : Finset Site)
    (F : C(SpinConfiguration N, ℝ)) (σ : SpinConfiguration N) :
    fieldResample β e h Λ (F * tilt e (-h) Λ) σ =
      resample β Λ F σ / resample β Λ (tilt e h Λ) σ := by
  rw [fieldResample_eq,mul_assoc,tilt_mul_neg,mul_one]

private theorem direction_volume (ht : IsTranslationInvariant μ) (hμ : IsFieldGibbs β e h μ)
    (u : Spin N) (r : ℕ) :
    h * (⟪u.val,magnetization μ⟫_ℝ - ⟪e.val,magnetization μ⟫_ℝ) * (box (r+1)).card ≤
      248 * |β| * ((box (r+1) \ box r).card : ℝ) := by
  let V := box (r+1)
  let G := tilt u h V * tilt e (-h) V
  have hu : (∫ σ, G σ ∂μ.toMeasure) ≤ Real.exp (surfaceCost β r) := by
    rw [← integral_fieldResample hμ V G]
    have hc : Continuous (fieldResample β e h V G) := continuous_fieldResample β e h V G
    refine (integral_mono (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
      (integrable_const (Real.exp (surfaceCost β r))) fun σ => ?_).trans_eq (by simp)
    rw [fieldResample_ratio,div_le_iff₀ (resample_tilt_pos β e h V σ)]
    exact resample_tilt_direction β e u h r σ
  have hi (v : Spin N) : Integrable (fun σ => ∑ x ∈ V, ⟪v.val,(σ x).val⟫_ℝ) μ.toMeasure :=
    (continuous_height_sum v V).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj := exp_integral_le μ (f := fun σ => h * (∑ x ∈ V, ⟪u.val,(σ x).val⟫_ℝ) +
      -h * ∑ x ∈ V, ⟪e.val,(σ x).val⟫_ℝ)
    ((continuous_const.mul (continuous_height_sum u V)).add
      (continuous_const.mul (continuous_height_sum e V)))
  simp only [Real.exp_add] at hj
  have he := Real.exp_le_exp.mp (hj.trans hu)
  rw [integral_add ((hi u).const_mul h) ((hi e).const_mul (-h)),integral_const_mul,
    integral_const_mul,integral_height ht,integral_height ht] at he
  exact (Eq.le (by ring)).trans he

theorem magnetization_le (hh : 0 < h) (ht : IsTranslationInvariant μ)
    (hμ : IsFieldGibbs β e h μ) (u : Spin N) :
    ⟪u.val,magnetization μ⟫_ℝ ≤ ⟪e.val,magnetization μ⟫_ℝ :=
  sub_nonpos.mp (nonpos_of_mul_nonpos_right
    (nonpos_of_surface (direction_volume ht hμ u)) hh)

/-- The magnetization points along the field. -/
theorem magnetization_direction (hh : 0 < h) (ht : IsTranslationInvariant μ)
    (hμ : IsFieldGibbs β e h μ) :
    magnetization μ = ⟪e.val,magnetization μ⟫_ℝ • e.val := by
  let M := magnetization μ
  have hle : ‖M‖ ≤ ⟪e.val,M⟫_ℝ := by
    by_cases hz : M = 0
    · simp [hz]
    have hn := norm_ne_zero_iff.mpr hz
    let u : Spin N := ⟨‖M‖⁻¹ • M,by simp [norm_smul,hn]⟩
    have h := magnetization_le hh ht hμ u
    change ⟪‖M‖⁻¹ • M,M⟫_ℝ ≤ _ at h
    rwa [real_inner_smul_left,real_inner_self_eq_norm_sq,sq,inv_mul_cancel_left₀ hn] at h
  change M = ⟪e.val,M⟫_ℝ • e.val
  have he : ‖e.val‖ = 1 := norm_eq_of_mem_sphere e
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  refine le_antisymm ?_ (sq_nonneg _)
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,he,mul_one,Real.norm_eq_abs,sq_abs,
    real_inner_comm e.val M]
  linarith only [pow_le_pow_left₀ (norm_nonneg M) hle 2]

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Recovery
end
