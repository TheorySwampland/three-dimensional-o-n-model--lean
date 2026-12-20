module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Compression
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Rayleigh

/-! Two roots above a fixed threshold, sphere.md, line 82. After finding
one such root, choose a trial polynomial vanishing there. Positivity of
the same quadratic form forces another root. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length

open MeasureTheory Polynomial Set

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem eventually_two_roots (hs : ∀ᵐ x ∂μ, x ∈ Icc (-1 : ℝ) 1)
    (hp : ∀ a b : ℝ, -1 ≤ a → a < b → b ≤ 1 → 0 < μ (Ioo a b))
    {c : ℝ} (hc : c < 1) :
    ∃ L : ℕ, ∀ P : Polynomial ℝ, L < P.natDegree → P.roots.toFinset.card = P.natDegree →
      (∀ Q : Polynomial ℝ, Q.natDegree < P.natDegree → (∫ x, P.eval x * Q.eval x ∂μ) = 0) →
      ∃ x ∈ P.roots, ∃ y ∈ P.roots, c < x ∧ x < y := by
  obtain ⟨A, B, hpos⟩ := exists_rayleigh_pair hs hp hc
  refine ⟨max A.natDegree B.natDegree, ?_⟩
  intro P hP hr ho
  have hroot (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
      ∃ u ∈ P.roots, c < u ∧ a * A.eval u + b * B.eval u ≠ 0 := by
    by_contra! hz
    have hd : (C a * A + C b * B).natDegree < P.natDegree :=
      (natDegree_add_le _ _).trans_lt
        ((max_le_max (natDegree_C_mul_le a A) (natDegree_C_mul_le b B)).trans_lt hP)
    have h := integral_shift_sq_nonpos hs (ne_zero_of_natDegree_gt hP) hr ho c hd
      (fun u hu hcu => by simpa only [eval_add, eval_mul, eval_C] using hz u hu hcu)
    simp only [eval_add, eval_mul, eval_C] at h
    exact (hpos a b hab).not_ge h
  obtain ⟨x, hx, hcx, hA⟩ := hroot 1 0 (.inl one_ne_zero)
  simp only [one_mul, zero_mul, add_zero] at hA
  obtain ⟨y, hy, hcy, hxy⟩ := hroot (B.eval x) (-A.eval x) (.inr (neg_ne_zero.mpr hA))
  have hne : x ≠ y := by
    rintro rfl
    exact hxy (by rw [neg_mul, mul_comm (B.eval x), add_neg_cancel])
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨x, hx, y, hy, hcx, h⟩
  · exact ⟨y, hy, x, hx, hcy, h⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length
