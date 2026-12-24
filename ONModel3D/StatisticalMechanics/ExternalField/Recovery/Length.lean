module

public import ONModel3D.StatisticalMechanics.ExternalField.Recovery.Direction

/-! A stationary Gibbs state in a positive field has at least the
spontaneous magnetization. Compare the field factor of a large cube
between this state and a maximizing state at zero field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Recovery

open Filter MeasureTheory PhaseDiagram
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β h : ℝ} {e : Spin N} {μ : ProbabilityMeasure (SpinConfiguration N)}

private theorem spontaneous_volume (ht : IsTranslationInvariant μ) (hμ : IsFieldGibbs β e h μ)
    (r : ℕ) :
    h * (spontaneousMagnetization N β - ⟪e.val,magnetization μ⟫_ℝ) * (box (r+1)).card ≤
      248 * |β| * ((box (r+1) \ box r).card : ℝ) := by
  let V := box (r+1)
  let m := spontaneousMagnetization N β
  let v : MagnetizationSphere N β := ⟨m • e.val,by
    simp [m,norm_smul,norm_eq_of_mem_sphere e,
      Real.norm_of_nonneg (spontaneousMagnetization_mem_Icc N β).1]⟩
  obtain ⟨ρ,hρ,hm⟩ := exists_ergodic_with_mean v
  have hi (κ : ProbabilityMeasure (SpinConfiguration N)) :
      Integrable (fun σ => ∑ x ∈ V, ⟪e.val,(σ x).val⟫_ℝ) κ.toMeasure :=
    (continuous_height_sum e V).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hlow (σ : SpinConfiguration N) : Real.exp (h * (V.card * m)) ≤
      Real.exp (surfaceCost β r) * resample β V (tilt e h V) σ := by
    have hj := exp_integral_le ρ (f := fun τ => h * ∑ x ∈ V, ⟪e.val,(τ x).val⟫_ℝ)
      (continuous_const.mul (continuous_height_sum e V))
    rw [integral_const_mul,integral_height hρ.2.1,hm,show ⟪e.val,v.val⟫_ℝ = m by
      simp [v,real_inner_smul_right,norm_eq_of_mem_sphere e]] at hj
    refine hj.trans ?_
    change (∫ τ, tilt e h V τ ∂ρ.toMeasure) ≤ _
    rw [← integral_updateLaw]
    exact Infrared.integral_le_of_resamplesWindow r (resamplesWindow_of_gibbs hρ.1 _)
      (update_window β _ σ) (tilt e h V).continuous (fun τ => (tilt_pos e h V τ).le)
      (tilt_depends e h V)
  have hu : (∫ σ, tilt e (-h) V σ ∂μ.toMeasure) ≤
      Real.exp (surfaceCost β r - h * (V.card * m)) := by
    rw [← integral_fieldResample hμ V (tilt e (-h) V)]
    have hc := continuous_fieldResample β e h V (tilt e (-h) V)
    refine (integral_mono (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
      (integrable_const (Real.exp (surfaceCost β r - h * (V.card * m)))) fun σ => ?_).trans_eq
        (by simp)
    have hr := fieldResample_ratio β e h V 1 σ
    have h1 : resample β V (1 : C(SpinConfiguration N,ℝ)) σ = 1 := by
      rw [← integral_updateLaw]
      simp
    rw [one_mul,h1] at hr
    rw [hr,div_le_iff₀ (resample_tilt_pos β e h V σ),Real.exp_sub,div_mul_eq_mul_div,
      le_div_iff₀ (Real.exp_pos _),one_mul]
    exact hlow σ
  have hj := exp_integral_le μ (f := fun σ => -h * ∑ x ∈ V, ⟪e.val,(σ x).val⟫_ℝ)
    (continuous_const.mul (continuous_height_sum e V))
  have he := Real.exp_le_exp.mp (hj.trans hu)
  rw [integral_const_mul,integral_height ht] at he
  unfold surfaceCost at he
  change h * (m - _) * (V.card : ℝ) ≤ _
  linarith only [he]

/-- A positive field gives at least the maximal zero-field magnetization. -/
theorem spontaneousMagnetization_le (hh : 0 < h) (ht : IsTranslationInvariant μ)
    (hμ : IsFieldGibbs β e h μ) :
    spontaneousMagnetization N β ≤ ⟪e.val,magnetization μ⟫_ℝ :=
  sub_nonpos.mp (nonpos_of_mul_nonpos_right
    (nonpos_of_surface (spontaneous_volume ht hμ)) hh)

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Recovery
end
