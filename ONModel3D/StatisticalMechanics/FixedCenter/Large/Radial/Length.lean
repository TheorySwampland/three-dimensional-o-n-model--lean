module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Polar
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Box

/-! One Gaussian vector with a source, integrated over its direction and over
lengths up to a bound, uniform-phase-diagram/arm/radial.md, lines 16–24. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial

open MeasureTheory Set Filter
open scoped InnerProductSpace Topology

variable {N : ℕ+}

/-- The mean of the exponential source over the direction. -/
def psi (r : ℝ) (v : SpinSpace N) : ℝ := ∫ s : Spin N, Real.exp (r * ⟪s.val, v⟫_ℝ) ∂sphereLaw N

theorem continuous_psi : Continuous fun x : ℝ × SpinSpace N => psi x.1 x.2 := by
  have h := continuous_parametric_integral_of_continuous (μ := sphereLaw N)
    (f := fun (x : ℝ × SpinSpace N) (s : Spin N) => Real.exp (x.1 * ⟪s.val, x.2⟫_ℝ))
    (((continuous_fst.comp continuous_fst).mul ((continuous_subtypeVal.comp continuous_snd).inner
      (𝕜 := ℝ) (continuous_snd.comp continuous_fst))).rexp) isCompact_univ
  rw [Measure.restrict_univ] at h
  exact h

theorem psi_pos (r : ℝ) (v : SpinSpace N) : 0 < psi r v :=
  integral_exp_pos (Continuous.integrable_of_hasCompactSupport
    ((continuous_const.mul (continuous_subtypeVal.inner (𝕜 := ℝ) continuous_const)).rexp)
      (.of_compactSpace _))

/-- The integral over lengths up to `R` with an additional factor. -/
def reach (g : ℝ → ℝ) (R : ℝ) (v : SpinSpace N) : ℝ :=
  ∫ r in (0 : ℝ)..R, r ^ ((N : ℕ) - 1) * (g r * Real.exp (-(r ^ 2 / 2)) * psi r v)

/-- The factor of the first moment. -/
def half (r : ℝ) : ℝ := r ^ 2 / 2

theorem source_eq (v : SpinSpace N) (s : Spin N) {r : ℝ} (hr : 0 < r) :
    Real.exp (-(‖r • s.val‖ ^ 2 / 2) + ⟪r • s.val, v⟫_ℝ) =
      Real.exp (-(r ^ 2 / 2)) * Real.exp (r * ⟪s.val, v⟫_ℝ) := by
  rw [Real.exp_add, norm_smul, norm_eq_of_mem_sphere s, mul_one, Real.norm_of_nonneg hr.le,
    real_inner_smul_left]

theorem reach_bounds {g : ℝ → ℝ} (h0 : ∀ r, 0 ≤ r → 0 ≤ g r) {v : SpinSpace N}
    {F : SpinSpace N → ℝ} (hF : Integrable F)
    (he : ∀ (s : Spin N) (r : ℝ), 0 < r → F (r • s.val) =
      g r * Real.exp (-(r ^ 2 / 2)) * Real.exp (r * ⟪s.val, v⟫_ℝ)) :
    Tendsto (fun R => reach g R v) atTop (𝓝 ((area N)⁻¹ * ∫ x, F x)) ∧
      ∀ R, 0 ≤ R → 0 ≤ reach g R v ∧ reach g R v ≤ (area N)⁻¹ * ∫ x, F x := by
  let f (r : ℝ) := r ^ ((N : ℕ) - 1) * (g r * Real.exp (-(r ^ 2 / 2)) * psi r v)
  obtain ⟨h1, h2⟩ := polar hF
  have h3 {r : ℝ} (hr : r ∈ Ioi (0 : ℝ)) : r ^ ((N : ℕ) - 1) *
      ∫ s : Spin N, F (r • s.val) ∂sphereLaw N = f r := by
    have h7 : ∫ s : Spin N, F (r • s.val) ∂sphereLaw N =
        ∫ s : Spin N, g r * Real.exp (-(r ^ 2 / 2)) * Real.exp (r * ⟪s.val, v⟫_ℝ) ∂sphereLaw N :=
      integral_congr_ae (ae_of_all _ fun s => he s r hr)
    rw [h7, integral_const_mul]
    rfl
  have h4 : IntegrableOn f (Ioi 0) := h1.congr_fun (fun r hr => h3 hr) measurableSet_Ioi
  have h5 : (area N)⁻¹ * ∫ x, F x = ∫ r in Ioi (0 : ℝ), f r := by
    rw [h2, ← mul_assoc, inv_mul_cancel₀ area_pos.ne', one_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun r hr => h3 hr
  have h6 {r : ℝ} (hr : 0 ≤ r) : 0 ≤ f r := mul_nonneg (pow_nonneg hr _)
    (mul_nonneg (mul_nonneg (h0 r hr) (Real.exp_pos _).le) (psi_pos r v).le)
  rw [h5]
  refine ⟨intervalIntegral_tendsto_integral_Ioi 0 h4 tendsto_id, fun R hR => ⟨?_, ?_⟩⟩
  · exact intervalIntegral.integral_nonneg hR fun r hr => h6 hr.1
  · rw [reach, intervalIntegral.integral_of_le hR]
    exact setIntegral_mono_set h4 ((ae_restrict_iff' measurableSet_Ioi).mpr
      (ae_of_all _ fun r hr => h6 (le_of_lt hr))) ((ae_of_all _ Ioc_subset_Ioi_self))

theorem reach_one (v : SpinSpace N) :
    Tendsto (fun R => reach (fun _ => 1) R v) atTop
        (𝓝 ((area N)⁻¹ * (Real.exp (‖v‖ ^ 2 / 2) * mass₀ N))) ∧
      ∀ R, 0 ≤ R → 0 ≤ reach (fun _ => 1) R v ∧
        reach (fun _ => 1) R v ≤ (area N)⁻¹ * (Real.exp (‖v‖ ^ 2 / 2) * mass₀ N) := by
  rw [← integral_source]
  exact reach_bounds (fun _ _ => zero_le_one) (integrable_source v)
    fun s r hr => by rw [source_eq v s hr, one_mul]

theorem reach_half (v : SpinSpace N) :
    Tendsto (fun R => reach half R v) atTop
        (𝓝 ((area N)⁻¹ * (Real.exp (‖v‖ ^ 2 / 2) * (mass₁ N + ‖v‖ ^ 2 / 2 * mass₀ N)))) ∧
      ∀ R, 0 ≤ R → 0 ≤ reach half R v ∧ reach half R v ≤
        (area N)⁻¹ * (Real.exp (‖v‖ ^ 2 / 2) * (mass₁ N + ‖v‖ ^ 2 / 2 * mass₀ N)) := by
  rw [← integral_square_source]
  refine reach_bounds (g := half) (fun r _ => ?_) (integrable_square_source v)
    fun s r hr => ?_
  · unfold half
    positivity
  · rw [source_eq v s hr, norm_smul, norm_eq_of_mem_sphere s, mul_one, Real.norm_of_nonneg hr.le,
      half]
    ring

theorem continuous_reach {g : ℝ → ℝ} (hg : Continuous g) (R : ℝ) :
    Continuous fun v : SpinSpace N => reach g R v := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 R
  exact (continuous_snd.pow _).mul (((hg.comp continuous_snd).mul
    (((continuous_snd.pow 2).div_const 2).neg.rexp)).mul
      (continuous_psi.comp (continuous_snd.prodMk continuous_fst)))


end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial
end
