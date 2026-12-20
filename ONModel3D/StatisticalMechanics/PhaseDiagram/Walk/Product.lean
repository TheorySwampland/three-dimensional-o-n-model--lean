module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Walk.Gaussian

/-! The three independent momentum coordinates contribute the cube
of the one-dimensional Gaussian bound, ising-ii/random.md, lines 143–148. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk

open MeasureTheory Real

def gaussianCube (c : ℝ) (f : ℝ → ℝ) (p : Cube) : ℝ :=
  exp (-c * ((f p.1.1.val)^2 + (f p.1.2.val)^2 + (f p.2.val)^2))

theorem integral_gaussianCube {c : ℝ} (f : ℝ → ℝ)
    (h : (∫ x : Angle, exp (-c * (f x.val)^2) ∂circle) ≤ √(π / c) / (2 * π)) :
    (∫ p, gaussianCube c f p ∂grid) ≤ (√(π / c) / (2 * π))^3 := by
  let g (x : Angle) := exp (-c * (f x.val)^2)
  have he : (∫ p, gaussianCube c f p ∂grid) = (∫ x, g x ∂circle)^3 := by
    simp only [gaussianCube, grid, mul_add, exp_add]
    rw [integral_prod_mul (fun z : Angle × Angle => g z.1 * g z.2) g,
      integral_prod_mul g g, pow_succ, sq]
  exact he.trans_le (pow_le_pow_left₀ (integral_nonneg fun _ => (exp_pos _).le) h _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk
end
