module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Walk.Circle

/-! Integer frequencies of one normalized momentum coordinate,
ising-ii/random.md, lines 116–132. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk

open MeasureTheory Real

theorem integral_cos_phase (n : ℤ) (a : ℝ) :
    (∫ x : Angle, Real.cos ((n : ℝ) * x.val + a) ∂circle) =
      if n = 0 then Real.cos a else 0 := by
  by_cases hn : n = 0
  · simp [hn]
  have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hc : Continuous (fun x : ℝ => cos ((n : ℝ) * x + a)) := by fun_prop
  rw [ite_eq_right hn, integral_circle hc, intervalIntegral.integral_comp_mul_add cos hn' a,
    integral_cos, show (n : ℝ) * π + a = n * (-π) + a + n * (2 * π) by ring,
    sin_add_int_mul_two_pi, sub_self, smul_zero, zero_div]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk
end
