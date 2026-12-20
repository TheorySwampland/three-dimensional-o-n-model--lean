module

public import ONModel3D.StatisticalMechanics.Prism.Contraction
public import ONModel3D.StatisticalMechanics.Prism.Entropy
public import ONModel3D.StatisticalMechanics.Prism.Variation

/-! Entropy control of the central two-layer deficit and of bounded
two-layer readings, ising-ii/prism/bridge.md, lines 19–38. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism

open MeasureTheory

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {Q : Measure (X × X)} [IsFiniteMeasure Q]
    {r s : C(X, ℝ)}
    (hsym : ∀ F G : C(X, ℝ), (∫ z, F z.1 * G z.2 ∂Q) = ∫ z, G z.1 * F z.2 ∂Q)
    (hpsd : ∀ F : C(X, ℝ), 0 ≤ ∫ z, F z.1 * F z.2 ∂Q)
    (hr : ∀ x, 0 < r x) (hs : ∀ x, 0 < s x)
    (hr₁ : (∫ z, r z.1 ∂Q) = 1)
    (hstep : ∀ G : C(X, ℝ), (∫ z, r z.1 * G z.2 ∂Q) = ∫ z, s z.2 * G z.2 ∂Q)

include hsym hr₁ in
omit [CompactSpace X] [OpensMeasurableSpace X] [IsFiniteMeasure Q] in
private theorem second_normalized : (∫ z, r z.2 ∂Q) = 1 := by
  simpa only [ContinuousMap.one_apply, one_mul, mul_one, hr₁] using hsym 1 r

include hsym hpsd hr hs hr₁ hstep

theorem deficit_bound :
    1 - (∫ z, Real.sqrt (r z.1) * Real.sqrt (r z.2) ∂Q) ≤
      (∫ z, r z.1 * Real.log (r z.1) ∂Q) - ∫ z, s z.2 * Real.log (s z.2) ∂Q := by
  have h := contraction hsym hpsd ⟨_, r.continuous.sqrt⟩ ⟨_, s.continuous.sqrt⟩
  simp only [ContinuousMap.coe_mk, Real.sq_sqrt (hr _).le, hr₁] at h
  exact h.trans (integral_sqrt_sub_sq_le_entropy Q hr hs hstep)

variable [OpensMeasurableSpace (X × X)]

theorem variation_deficit_bound :
    (∫ z, |r z.1 - r z.2| ∂Q)^2 ≤
      8 * ((∫ z, r z.1 * Real.log (r z.1) ∂Q) - ∫ z, s z.2 * Real.log (s z.2) ∂Q) :=
  (variation_sq_le Q r hr hr₁ (second_normalized hsym hr₁)).trans
    (mul_le_mul_of_nonneg_left (deficit_bound hsym hpsd hr hs hr₁ hstep) (by norm_num))

theorem test_deficit_bound (F : C(X × X, ℝ)) (M : ℝ) (hM : ∀ z, |F z| ≤ M) :
    ((∫ z, F z * r z.1 ∂Q) - (∫ z, F z * r z.2 ∂Q))^2 ≤
      8 * M^2 * ((∫ z, r z.1 * Real.log (r z.1) ∂Q) - ∫ z, s z.2 * Real.log (s z.2) ∂Q) :=
  (test_variation_sq_le Q r hr hr₁ (second_normalized hsym hr₁) F M hM).trans
    (mul_le_mul_of_nonneg_left (deficit_bound hsym hpsd hr hs hr₁ hstep)
      (mul_nonneg (by norm_num) (sq_nonneg M)))

end QFTModel.ONModel3D.StatisticalMechanics.Prism
end
