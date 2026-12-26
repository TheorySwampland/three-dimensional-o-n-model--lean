module

public import ONModel3D.StatisticalMechanics.Susceptibility.Optimal.Value

/-! A half-turn on a union of components of the effective graph
leaves the angle weight fixed and reverses the sign of a crossing
two-point insertion, xy-cft/kelvin/bond.md. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Optimal

open MeasureTheory PhaseDiagram.XY
open QuantumFieldTheory.SpinField.NonGaussian.Bridge

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]

theorem separate (g : Graph I E) (q : I → ℝ) {D : Finset I}
    (hh : ∀ e, 0 < g.weaken q e → (g.left e ∈ D ↔ g.right e ∈ D))
    (x y : I) (hx : x ∈ D) (hy : y ∉ D) : response g q x y = 0 := by
  let u (i : I) := if i ∈ D then (-1 : Circle) else 1
  let p := evaluation x / evaluation y
  let W := angleWeight g.charge (g.weaken q) 1
  have hu (e : E) (he : 0 < g.weaken q e) : g.charge e u = 1 := by
    change u (g.left e) / u (g.right e) = 1
    simp only [u, hh e he, div_self']
  have hw (z : I → Circle) : W (u * z) = W z := by
    unfold W angleWeight
    apply congrArg Real.exp
    refine Finset.sum_congr rfl fun e _ => ?_
    rcases (g.weaken_nonneg q e).eq_or_lt with he | he
    · rw [← he, zero_mul, zero_mul]
    rw [map_mul, hu e he, one_mul]
  have hp : p u = -1 := by
    change u x / u y = -1
    simp [u, hx, hy]
  let F (z : I → Circle) := re (p z) * W z
  have hF (z : I → Circle) : F (u * z) = -F z := by
    unfold F
    rw [hw, map_mul, hp]
    simp [re]
  have hi := integral_mul_left_eq_self (μ := product I) F u
  simp only [hF, integral_neg] at hi
  have hc : coefficient g.charge (g.weaken q) p = 0 := by
    change (∫ z, F z ∂product I) = 0
    linarith only [hi]
  rw [response, fourier, hc, zero_div, mul_zero]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Optimal
