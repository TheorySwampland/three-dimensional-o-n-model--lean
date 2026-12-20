module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The scalar estimate for the edge influence coefficient in
ising-ii/random.md, lines 49–58 and 86–91. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

theorem tanh_le_self {x : ℝ} (hx : 0 ≤ x) : Real.tanh x ≤ x := by
  rcases hx.eq_or_lt with he | hp
  · rw [← he, Real.tanh_zero]
  obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh hp
    Real.continuous_sinh.continuousOn (fun t _ => Real.hasDerivAt_sinh t)
  rw [Real.sinh_zero, sub_zero, sub_zero] at he
  rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos x), mul_comm x,
    ← div_le_iff₀ hp, ← he, Real.cosh_le_cosh, abs_of_pos hu.1, abs_of_pos hp]
  exact hu.2.le

end QFTModel.ONModel3D.StatisticalMechanics.Directional
