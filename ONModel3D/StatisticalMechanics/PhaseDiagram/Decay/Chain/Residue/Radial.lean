module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Well

/-! The window `well ε` only depends on the distance and is uniformly continuous. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric Set
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space laplacian)
open Tensor (radial IsProfile)
open scoped Topology

variable {ε : ℝ} {x y : Space}

/-- The profile of the cutoff in the inverse distance, cut off near the origin. -/
def profile (ε : ℝ) (s : ℝ) : ℝ :=
  Real.smoothTransition (6 * ε * s - 3) * Real.smoothTransition (2 - (s⁻¹) ^ 2 / ε ^ 2) *
    Real.smoothTransition (3 - ε * s)

theorem profile_isProfile (hε : 0 < ε) : IsProfile (profile ε) (1 / (2 * ε)) (3 / ε) := by
  have hz (s : ℝ) (hs : s ≤ 1 / (2 * ε)) : profile ε s = 0 := by
    have h : 6 * ε * s - 3 ≤ 0 := by
      rw [le_div_iff₀ (by positivity)] at hs
      linarith
    simp [profile,Real.smoothTransition.zero_of_nonpos h]
  refine ⟨?_,by positivity,by positivity,hz,fun s hs => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro s
    by_cases h : s < 1 / (2 * ε)
    · have h1 : profile ε =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds h] with u hu using hz u (le_of_lt hu)
      exact contDiffAt_const.congr_of_eventuallyEq h1
    · have hs : s ≠ 0 := by
        have : 0 < 1 / (2 * ε) := by positivity
        intro h0
        rw [h0] at h
        exact h this
      have h1 : ContDiffAt ℝ 2 (fun s : ℝ => 2 - (s⁻¹) ^ 2 / ε ^ 2) s :=
        contDiffAt_const.sub (((contDiffAt_inv ℝ hs).pow 2).div_const _)
      exact ((Real.smoothTransition.contDiffAt.comp s (by fun_prop)).mul
        (Real.smoothTransition.contDiffAt.comp s h1)).mul
          (Real.smoothTransition.contDiffAt.comp s (by fun_prop))
  · have h : 3 - ε * s ≤ 0 := by
      rw [div_le_iff₀ hε] at hs
      linarith
    simp [profile,Real.smoothTransition.zero_of_nonpos h]

theorem profile_cap (hε : 0 < ε) (hx : ε / 2 < ‖x‖) : radial 0 (profile ε) x = cap ε x := by
  have h0 : 0 < ‖x‖ := (by positivity : (0:ℝ) < ε / 2).trans hx
  have h1 : 1 ≤ 3 - ε * ‖x‖⁻¹ := by
    have : ε * ‖x‖⁻¹ ≤ 2 := by
      rw [← div_eq_mul_inv,div_le_iff₀ h0]
      linarith
    linarith
  rw [radial,sub_zero,profile,Real.smoothTransition.one_of_one_le h1,mul_one,inv_inv]
  by_cases h3 : 3 / 2 * ε ≤ ‖x‖
  · have h4 := cap_zero hε h3
    rw [cap] at h4
    rw [h4,mul_zero,cap,h4]
  · rw [Real.smoothTransition.one_of_one_le (by
      have : 2 / 3 ≤ ε * ‖x‖⁻¹ := by
        rw [← div_eq_mul_inv,le_div_iff₀ h0]
        linarith
      linarith),one_mul]
    rfl

/-- The window is a function of the distance. -/
theorem well_norm (hε : 0 < ε) (h : ‖x‖ = ‖y‖) : well ε x = well ε y := by
  by_cases hx : ‖x‖ < ε
  · rw [well_eq_zero hε (.inl hx),well_eq_zero hε (.inl (h ▸ hx))]
  have h1 (z : Space) (hz : ε ≤ ‖z‖) : laplacian (cap ε) z =
      deriv (deriv (profile ε)) ‖z‖⁻¹ * (‖z‖⁻¹) ^ 4 := by
    have h2 : cap ε =ᶠ[𝓝 z] radial 0 (profile ε) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (show ε / 2 < ‖z‖ by linarith)] with u hu using (profile_cap hε hu).symm
    rw [laplacian_congr h2,(profile_isProfile hε).laplacian_radial,sub_zero]
  have hx' := not_lt.mp hx
  rw [well,well,h1 x hx',h1 y (h ▸ hx'),h]

/-- The modulus of continuity in the distance. -/
theorem well_modulus (hε : 0 < ε) {η : ℝ} (hη : 0 < η) : ∃ κ : ℝ, 0 < κ ∧ ∀ x y : Space,
    |‖x‖ - ‖y‖| ≤ κ → |well ε x - well ε y| ≤ η := by
  obtain ⟨κ,hκ,h⟩ := Metric.uniformContinuous_iff.mp
    ((compact_well hε).uniformContinuous_of_continuous (continuous_well ε)) η hη
  let e : Space := EuclideanSpace.single 0 1
  have he (t : ℝ) (ht : 0 ≤ t) : ‖t • e‖ = t := by
    rw [norm_smul,Real.norm_of_nonneg ht]
    simp [e]
  refine ⟨κ / 2,by positivity,fun x y hxy => ?_⟩
  rw [well_norm hε (he _ (norm_nonneg x)).symm,well_norm hε (he _ (norm_nonneg y)).symm]
  rw [← Real.dist_eq]
  refine (h (a := ‖x‖ • e) (b := ‖y‖ • e) ?_).le
  rw [dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs]
  have : ‖e‖ = 1 := by simp [e]
  rw [this,mul_one]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
