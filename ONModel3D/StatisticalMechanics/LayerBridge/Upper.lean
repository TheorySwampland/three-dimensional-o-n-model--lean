module

public import ONModel3D.StatisticalMechanics.LayerBridge.Power
public import ONModel3D.StatisticalMechanics.Lateral.Iteration

/-! Upper estimate for the transfer ratio with two fixed ends,
ising-ii/lateral.md, lines 57–66. The insertion product can have either
sign. Only the unmodified kernel powers must be strictly positive. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge

open Prism Lateral

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] [T2Space X]

theorem power_upper (A : Transfer X) (U : ℤ → C(X × X, ℝ)) (c : ℤ → ℝ) (s : ℤ) (m r : ℕ)
    (h : ∀ l ∈ Finset.range m, BoundedStep A (U (s+l)) (c (s+l))) (x y : X) :
    A.pairing (power A r x) (run A U s m (power A r y)) / power A (r+m+r+1) x y ≤
      Real.exp ((∑ l ∈ Finset.range m, c (s+l)) + m * speed A +
        Real.log (power A (2*r+1) x x) / 2 + Real.log (power A (2*r+1) y y) / 2 -
        Real.log (power A (r+m+r+1) x y)) := by
  have hp := pairing_run_le A U c s m h (power A r x) (power A r y)
  rw [← power_add, ← power_add, ← two_mul] at hp
  have he (z : X) : Real.exp (Real.log (power A (2*r+1) z z) / 2) =
      Real.sqrt (power A (2*r+1) z z) := by
    rw [← Real.log_sqrt (power_pos A _ _ _).le, Real.exp_log (Real.sqrt_pos.mpr (power_pos A _ _ _))]
  rw [Real.exp_sub, Real.exp_log (power_pos A _ _ _), Real.exp_add, Real.exp_add, Real.exp_add,
    he, he, Real.exp_natCast_mul, mul_comm _ (Real.exp (speed A)^m)]
  exact div_le_div_of_nonneg_right ((le_abs_self _).trans hp) (power_pos A _ _ _).le

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge
end
