module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Twist
import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.LogTaylor

/-! Uniform lower bounds for the offset kernel in embedding/polynomial.md, lines 53–73.
The unrotated summand keeps the kernel positive for every offset, so a single
logarithmic Taylor estimate applies on the entire real line. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Generator

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (A : Generator E) {x y : E} {δ b C D L : ℝ}

private theorem abs_inner_rotation_le (t : ℝ) (hx : ‖x‖ ≤ C) (hy : ‖y‖ ≤ D) :
    |⟪A.rotation t x, y⟫_ℝ| ≤ C * D := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [(A.rotation t).norm_map]
  exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)

theorem le_twist (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hx : ‖x‖ ≤ D) (hy : ‖y‖ ≤ D)
    (hxy : L ≤ ⟪x, y⟫_ℝ) (hbL : b ≤ (1 - δ) * L - δ * D^2) (u : ℝ) :
    b ≤ A.twist δ u x y := by
  refine hbL.trans ?_
  rw [sub_eq_add_neg, ← mul_neg, sq]
  exact add_le_add (mul_le_mul_of_nonneg_left hxy (sub_nonneg.mpr hδ1))
    (mul_le_mul_of_nonneg_left (abs_le.mp (A.abs_inner_rotation_le _ hx hy)).1 hδ.le)

theorem exp_le_twist (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hb : 0 < b)
    (hx : ‖x‖ ≤ D) (hy : ‖y‖ ≤ D) (hAx : ‖A.op x‖ ≤ C) (hAy : ‖A.op y‖ ≤ C)
    (hxy : L ≤ ⟪x, y⟫_ℝ) (hbL : b ≤ (1 - δ) * L - δ * D^2) (u : ℝ) :
    ⟪x, y⟫_ℝ * Real.exp (u * (⟪A.op x, y⟫_ℝ / ⟪x, y⟫_ℝ) -
      (δ⁻¹ * C^2 / b + (C * D / b)^2) * u^2 / 2) ≤ A.twist δ u x y := by
  have hf := A.le_twist hδ hδ1 hx hy hxy hbL
  have hh (t : ℝ) :
      |-(δ⁻¹ * ⟪A.rotation (t / δ) (A.op x), A.op y⟫_ℝ)| ≤ δ⁻¹ * C^2 := by
    rw [abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hδ), sq]
    exact mul_le_mul_of_nonneg_left (A.abs_inner_rotation_le _ hAx hAy)
      (inv_pos.mpr hδ).le
  have hlog := log_taylor_lower
    (fun t => A.hasDerivAt_twist hδ t x y) (fun t => A.hasDerivAt_twist_first hδ t x y)
    hb hf (fun t => A.abs_inner_rotation_le (t / δ) hAx hy) hh u
  have he := Real.exp_le_exp.mpr (le_sub_iff_add_le.mp hlog)
  rw [Real.exp_add, Real.exp_log (hb.trans_le (hf 0)), Real.exp_log (hb.trans_le (hf u)),
    mul_comm _ (A.twist δ 0 x y), A.twist_zero, zero_div, A.rotation_zero_apply] at he
  exact he

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Generator
end
