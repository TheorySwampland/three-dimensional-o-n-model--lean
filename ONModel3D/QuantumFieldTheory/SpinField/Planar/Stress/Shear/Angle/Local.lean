module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle.Estimate

/-! Local differential inequality, before integrating in the radius.
All terms refer to finite derivatives at one width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle

open QFTInfra.Foundation QFTInfra.CFT Stress.Geometry
open Real Filter Matrix
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U D : Point 2 → E} {P K : Fin 3 → Point 2 → E} {r : ℝ}

private theorem eliminate {t b v k d s n : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1 / 10) (hb : 0 ≤ b) (h₀ : b = 6 * d + t * b)
    (h₁ : v = 6 * s + k) (h₂ : 2 * n ≤ 2 * s + k)
    (h₃ : k ≤ t * (10 * v + 45 * b)) :
    0 ≤ d ∧ (1 - 10 * t) * n ≤ (1 + 20 * t) * s + 270 * t * d := by
  have hd : b ≤ 12 * d := by
    linarith only [h₀, hb, mul_le_mul_of_nonneg_right ht' hb]
  rw [h₁] at h₃
  refine ⟨by linarith only [hb, hd], ?_⟩
  linarith only [mul_le_mul_of_nonneg_left hd ht, h₃,
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 1 - 10 * t by linarith only [ht'])]

theorem local_bound (hg : Gram U D P K) (hi : Isotropic U) (hl : Lowering P K r)
    (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    0 ≤ ⟪U (e 0), D (e 0)⟫ ∧
    (1 - 10 * r ^ 4) * (3 * mass (test U) + 8 / 9 * deficit U) ≤
      (1 + 20 * r ^ 4) * rate U D + 270 * r ^ 4 * ⟪U (e 0), D (e 0)⟫ := by
  have hb := hg.base_eq
  rw [hl.base_eq] at hb
  exact eliminate (by positivity)
    ((pow_le_pow_left₀ hr.le hr' 4).trans (by norm_num))
    (base_nonneg P) hb hg.cost_eq (hg.divergence_bound hi) (hl.estimate hg.translate)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle
end
