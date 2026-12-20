module

public import ONModel3D.StatisticalMechanics.LeeYang.SphereStep

/-! Single-spin moments of a real linear field,
continuity/star.md, lines 15–22. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

open MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+}

private noncomputable def complexField (H : SpinSpace N) : SpinSpace N →ₗ[ℝ] ℂ where
  toFun v := (⟪v, H⟫_ℝ : ℂ)
  map_add' _ _ := by rw [inner_add_left, Complex.ofReal_add]
  map_smul' _ _ := by rw [real_inner_smul_left, Complex.ofReal_mul, Complex.real_smul]; rfl

private theorem complexField_moment (H : SpinSpace N) (n : ℕ) :
    (∫ s : Spin N, complexField H s.val ^ n ∂sphereLaw N) =
      ((∫ s : Spin N, ⟪s.val, H⟫_ℝ ^ n ∂sphereLaw N : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  simp only [Complex.ofReal_pow]
  rfl

theorem real_moment_step (H : SpinSpace N) (n : ℕ) :
    ((N.val : ℝ) + n) * (∫ s : Spin N, ⟪s.val, H⟫_ℝ ^ (n+2) ∂sphereLaw N) =
      ((n : ℝ) + 1) * ‖H‖ ^ 2 * (∫ s : Spin N, ⟪s.val, H⟫_ℝ ^ n ∂sphereLaw N) := by
  have he : (∑ k, complexField H (Length.pole k) ^ 2) = ((‖H‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.real_norm_sq_eq, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (⟪Length.pole k, H⟫_ℝ : ℂ) ^ 2 = _
    rw [Length.inner_pole, Complex.ofReal_pow]
  apply Complex.ofReal_injective
  simpa only [complexField_moment, he, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_natCast, Complex.ofReal_one] using LeeYang.sphereMoment_step (complexField H) n

theorem real_moment_odd (H : SpinSpace N) (n : ℕ) :
    (∫ s : Spin N, ⟪s.val, H⟫_ℝ ^ (2*n+1) ∂sphereLaw N) = 0 := by
  apply Complex.ofReal_injective
  rw [← complexField_moment, LeeYang.sphereMoment_odd, Complex.ofReal_zero]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
