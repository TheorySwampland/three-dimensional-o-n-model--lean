module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.InverseSquare
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! An inverse-square bound on the extended spectral density and an
integrable weight for the sampled Fourier transforms in dimension three. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral

open MeasureTheory Filter QFTInfra.Foundation Critical

variable {w : Point 2 → ℝ} {A : ℝ → ℝ}

/-- The weighted monotonicity controls the unit ball. Farther out, only
the bounded size of the frequency cell enters the constant. -/
theorem exists_density_bound (ha : AxialProfile w A)
    (hs : ∀ p ∉ frequencyCell, w p = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ p ∂volume, w p ≤ C / ‖p‖ ^ 2 := by
  obtain ⟨M,_,hM⟩ := frequencyCell_compact.isBounded.exists_pos_norm_le
  have hA := ha.nonneg 1 ⟨zero_lt_one,le_rfl⟩
  refine ⟨1 + A 1 + A 1 * M ^ 2,by positivity,?_⟩
  filter_upwards [ha.upper,ae_frequency_pos] with p hu hp
  by_cases hx : p ∈ frequencyCell
  · refine (hu hp).trans ?_
    rw [le_div_iff₀ (by positivity)]
    rcases le_total ‖p‖ 1 with h | h
    · rw [min_eq_right h,mul_comm]
      have hl : ‖p‖ ^ 2 * A ‖p‖ ≤ 1 ^ 2 * A 1 :=
        ha.weighted ⟨hp,h⟩ ⟨zero_lt_one,le_rfl⟩ h
      linarith only [hl,mul_nonneg hA (sq_nonneg M)]
    · rw [min_eq_left h]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le (hM p hx) 2) hA).trans
        (le_add_of_nonneg_left (by positivity))
  · rw [hs p hx]
    positivity

/-- Two powers of Fourier decay make the inverse square integrable at infinity. -/
theorem integrable_majorant :
    Integrable (fun q : Point 2 => ‖q‖⁻¹ ^ 2 * (1 + ‖q‖)⁻¹ ^ 2) := by
  have hi := (integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_inverseSquare 1)
  have ho : Integrable (fun q : Point 2 => ((1 + ‖q‖) ^ 4)⁻¹) := by
    have h : (Module.finrank ℝ (Point 2) : ℝ) < 4 := by simp [Point]; norm_num
    have he (q : Point 2) : (1 + ‖q‖) ^ (-(4 : ℝ)) = ((1 + ‖q‖) ^ 4)⁻¹ := by
      rw [Real.rpow_neg (by positivity),Real.rpow_ofNat]
    simpa only [he] using (integrable_one_add_norm (μ := volume) h)
  apply (hi.add (ho.const_mul 4)).mono'
  · fun_prop
  filter_upwards with q
  rw [Real.norm_of_nonneg (by positivity),Pi.add_apply]
  by_cases h : q ∈ Metric.closedBall (0 : Point 2) 1
  · rw [Set.indicator_of_mem h,inverseSquare,← inv_pow]
    refine (mul_le_of_le_one_right (sq_nonneg _) ?_).trans (le_add_of_nonneg_right (by positivity))
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by simp))
  · rw [Set.indicator_of_notMem h,zero_add]
    have hq : 1 < ‖q‖ := by simpa [Metric.mem_closedBall] using h
    have hb : ‖q‖⁻¹ ≤ 2 * (1 + ‖q‖)⁻¹ := by
      rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ (by linarith) (by positivity)]
      linarith
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb 2)
      (sq_nonneg _)).trans_eq ?_
    rw [← inv_pow]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral
end
