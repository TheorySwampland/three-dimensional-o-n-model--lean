module

public import ONModel3D.StatisticalMechanics.Cylinder.Expansion.Definition
import Mathlib.Tactic

/-! The diagonal Taylor term is exactly the sum of the three second
moments, each weighted by the square of its own frequency. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Expansion

open Shape (Frequency Box)
open Stiffness.Slab (lift torusKernel)
open FixedCenter.Large (prismMap)

theorem quadratic {N : ℕ+} (L : ℕ+) (M : ℕ) [NeZero M] (j : Fin N) (β : ℝ)
    {h : ℝ} (hh : 0 < h) (k : Frequency) :
    (∑ x : Box L M, torusKernel 0 j β h (prismMap (M*L.val) L.val) x *
      ((∑ i, (angle L M k x i)^2)/2)) =
    (2*Real.pi)^2 / (L.val:ℝ)^2 * ∑ i, (mode M k i)^2 * Mass.moment L M j β h i / h^2 := by
  simp only [Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Mass.moment, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [angle]
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Expansion
