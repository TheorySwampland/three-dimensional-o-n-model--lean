module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Feature

/-! A single word of the exponential Gram kernel gives a lower bound for the
transfer norm. This is the one-site test needed in density-energy.md (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Sector

open MeasureTheory Filter FixedCenter.Large.Charge
open scoped ComplexConjugate

variable {Y A : Type*} [TopologicalSpace Y] [CompactSpace Y] [R1Space Y] [MeasurableSpace Y]
  [BorelSpace Y] [SecondCountableTopology Y] [Fintype A] (μ : Measure Y) [IsFiniteMeasure μ]

/-- The positive feature expansion dominates any selected tensor word. -/
theorem word_le (Φ : A → C(Y, ℂ)) (f : C(Y, ℂ)) (n : ℕ) (w : Fin n → A) :
    ((n.factorial : ℝ))⁻¹ * ‖amplitude μ Φ f n w‖^2 ≤
      top μ (expKernel (gram Φ Φ)) * ∫ y, ‖f y‖^2 ∂μ := by
  have ht := (Complex.continuous_re.tendsto _).comp (tendsto_partialForm (μ := μ) Φ Φ f f)
  have hb := (bounded_top (μ := μ) (expKernel (gram Φ Φ))).2 f
  rw [moment_zero, moment_one] at hb
  refine le_trans (ge_of_tendsto ht ?_) hb
  filter_upwards [eventually_gt_atTop n] with m hm
  rw [Function.comp_apply, partialForm_self, Complex.ofReal_re]
  refine le_trans ?_ (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun _ _ =>
    by positivity) (Finset.mem_range.mpr hm))
  exact Finset.single_le_sum (f := fun u => ((n.factorial : ℝ))⁻¹ * ‖amplitude μ Φ f n u‖^2)
    (fun _ _ => by positivity) (Finset.mem_univ w)

omit [Fintype A] [CompactSpace Y] [R1Space Y] [BorelSpace Y] [SecondCountableTopology Y]
    [IsFiniteMeasure μ] in
theorem amplitude_power (Φ : A → C(Y, ℂ)) (a : A) (n : ℕ) :
    amplitude μ Φ (star (Φ a ^ n)) n (fun _ => a) =
      ((∫ y, ‖Φ a y ^ n‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  rw [amplitude, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ContinuousMap.star_apply,
    ContinuousMap.pow_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Taking the conjugate power as test vector extracts one full factor of
the squared norm, including when it vanishes. -/
theorem feature_le (Φ : A → C(Y, ℂ)) (a : A) (n : ℕ) :
    ((n.factorial : ℝ))⁻¹ * (∫ y, ‖Φ a y ^ n‖ ^ 2 ∂μ) ≤
      top μ (expKernel (gram Φ Φ)) := by
  have h := word_le μ Φ (star (Φ a ^ n)) n (fun _ => a)
  have hp : 0 ≤ ∫ y, ‖Φ a y ^ n‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  simp only [amplitude_power, Complex.norm_real, Real.norm_of_nonneg hp,
    ContinuousMap.star_apply, norm_star, ContinuousMap.pow_apply] at h
  rcases hp.eq_or_lt with hz | hz
  · rw [← hz, mul_zero]
    exact top_nonneg _
  exact le_of_mul_le_mul_right (by rw [mul_assoc, ← sq]; exact h) hz

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Sector
end
