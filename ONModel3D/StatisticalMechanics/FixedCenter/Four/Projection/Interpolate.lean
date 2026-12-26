module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Projection.Resolvent
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Harmonic.Quadratic

/-! Exponential-moment form of the entropy comparisons in
`response/entropy.md`. Normalize each projected exponential before
interpolation. A common cost for the two half-powers controls their sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Projection

open MeasureTheory Five.Band
open scoped InnerProductSpace

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem interpolate {s t d : ℝ} {f : Ω → ℝ} (hf : Continuous f) (hs : 0 < s)
    (ht : 0 ≤ t) (hle : t ≤ s)
    (h : (∫ x, Real.exp (s * f x) ∂μ) ≤ Real.exp (s * d)) :
    (∫ x, Real.exp (t * f x) ∂μ) ≤ Real.exp (t * d) := by
  let a := t / s
  have ha : 0 ≤ a := div_nonneg ht hs.le
  have hb : 0 ≤ 1-a := sub_nonneg.mpr ((div_le_one hs).mpr hle)
  let g (x) := Real.exp (s * (f x - d))
  have hi : Integrable g μ :=
    (((hf.sub continuous_const).const_mul _).rexp).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hg : (∫ x, g x ∂μ) ≤ 1 := by
    simp only [g, mul_sub, Real.exp_sub, integral_div]
    exact (div_le_one (Real.exp_pos _)).mpr h
  rw [← div_le_one (Real.exp_pos _), ← integral_div]
  refine (integral_mono_of_nonneg (.of_forall fun _ => by positivity)
    ((hi.const_mul a).add (integrable_const (1-a))) (.of_forall fun x => ?_)).trans ?_
  · have he : t * f x - t * d = a • (s * (f x - d)) + (1-a) • (0:ℝ) := by
      rw [smul_eq_mul, smul_eq_mul, mul_zero, add_zero, ← mul_assoc,
        show a * s = t from div_mul_cancel₀ _ hs.ne', mul_sub]
    rw [← Real.exp_sub, he]
    simpa only [Pi.add_apply, g, smul_eq_mul, Real.exp_zero, mul_one] using
      convexOn_exp.2 (Set.mem_univ (s * (f x - d))) (Set.mem_univ 0) ha hb
        (by ring : a + (1-a) = 1)
  · rw [integral_add' (hi.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul]
    linarith only [mul_le_mul_of_nonneg_left hg ha]

variable {k : ℕ} {Z : Ω → Space k} {S T : Space k →ₗ[ℝ] Space k} {p t P : ℝ}

theorem add_shell (hZ : Continuous Z) (ht : 0 ≤ t) (hs : ∀ v, massive (p^2) (S v) = v)
    (hu : ∀ v, massive ((4*p)^2) (T v) = v)
    (hi : (∫ x, Real.exp (t * (30*p^2*‖S (Z x)‖^2)) ∂μ) ≤ Real.exp P)
    (hj : (∫ x, Real.exp (2*t * ⟪Z x,T (Z x)⟫_ℝ) ∂μ) ≤ Real.exp P) :
    (∫ x, Real.exp (t * ⟪Z x,S (Z x)⟫_ℝ) ∂μ) ≤ Real.exp P := by
  let f (x) := 15*t*p^2*‖S (Z x)‖^2
  let g (x) := t * ⟪Z x,T (Z x)⟫_ℝ
  have hf : Continuous f := ((S.continuous_of_finiteDimensional.comp hZ).norm.pow 2).const_mul _
  have hg : Continuous g := (hZ.inner (T.continuous_of_finiteDimensional.comp hZ)).const_mul _
  have hh : (∫ x, Real.exp (f x + g x) ∂μ) ≤ Real.exp P := by
    refine Five.Harmonic.integral_exp_add_le hf hg ?_ ?_
    · simpa only [show ∀ x, 2*f x = t * (30*p^2*‖S (Z x)‖^2) by intro x; unfold f; ring] using hi
    · simpa only [g, mul_assoc] using hj
  refine (integral_mono_of_nonneg (.of_forall fun _ => (Real.exp_pos _).le)
    ((hf.add hg).rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
    (.of_forall fun x => Real.exp_le_exp.mpr ?_)).trans hh
  change _ ≤ f x + g x
  unfold f g
  linarith only [mul_le_mul_of_nonneg_left (shell hs hu (Z x)) ht]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Projection
end
