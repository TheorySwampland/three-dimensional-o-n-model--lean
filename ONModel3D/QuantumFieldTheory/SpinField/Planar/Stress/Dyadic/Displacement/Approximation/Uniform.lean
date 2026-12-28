module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Approximation.Continuous
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Noise.Compact

/-!
# A uniform degree bound for noisy bounded tests
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Approximation

variable {m : ℕ}

open Filter MeasureTheory Gap.Report

/-- Every eventual complexity bound for fixed polynomials can be made
uniform over all bounded tests of the same noisy report. -/
theorem uniform_fit {noise : ProbabilityMeasure ℝ} (hn : noise.toMeasure ≪ volume)
    {a ε : ℝ} (ha : 0 < a) (he : 0 < ε)
    (P : ℕ → Poly m → Prop) (hP : ∀ p, ∀ᶠ n in atTop, P n p) :
    ∀ᶠ n in atTop, ∀ q : Values m → ℝ, Test q 1 → ∃ p : Poly m, P n p ∧ ∀ y : Values m,
      |smooth noise q y - MvPolynomial.eval y p| ≤ ε * Real.exp (a * ‖y‖ ^ 2) := by
  have he' : 0 < ε / 2 := half_pos he
  obtain ⟨R, _, hR⟩ := large_radius ha he'
  refine uniform_smooth hn (isCompact_closedBall (0 : Values m) R) he' ?_
  intro w hw
  obtain ⟨p,hp⟩ := fit_continuous (continuous_smooth hn hw) (smooth_test noise hw).2 a ha _ he'
  filter_upwards [hP p] with n hpn q hq hnear
  refine ⟨p,hpn, fun y => ?_⟩
  have hd : |smooth noise q y - smooth noise w y| ≤ ε / 2 * Real.exp (a * ‖y‖ ^ 2) := by
    rw [← Real.dist_eq]
    by_cases hy : ‖y‖ ≤ R
    · exact (hnear y (by simpa only [Metric.mem_closedBall, dist_zero_right] using hy)).le.trans
        (le_mul_of_one_le_right he'.le (Real.one_le_exp_iff.mpr (by positivity)))
    · exact (smooth_two noise hq hw y y).trans (hR _ (le_of_not_ge hy))
  exact ((abs_sub_le _ _ _).trans (add_le_add hd (hp y))).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Approximation
end
