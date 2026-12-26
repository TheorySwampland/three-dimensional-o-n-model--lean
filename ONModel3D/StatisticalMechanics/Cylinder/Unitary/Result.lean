module

public import ONModel3D.StatisticalMechanics.Cylinder.Unitary.Bound
public import ONModel3D.StatisticalMechanics.Cylinder.Unitary.Cut
import Mathlib.Tactic

/-! Difference and cutoff versions of the dimension-free
stabilizer estimate for second-layer observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Unitary

open MeasureTheory Representation
open scoped InnerProductSpace ComplexConjugate

open Restriction

variable {N L d : ℕ+} (μ : Measure (Layer N L)) [IsProbabilityMeasure μ] (β : ℝ)
variable {R : Action N d}

def test (R : Action N d) (g : GroupO N) (y : Square L) (v w : W μ β) :=
  ∫ h : H N, conj (LinearMap.trace ℂ _ (R (g*h.val))) * ⟪v,U μ β (g*h.val) y w⟫_ℂ
    ∂Character.haar (H N)

theorem sub_left (hR : IsType R) (g : GroupO N) (y : Square L) (v v' w : W μ β) :
    test μ β R g y (v-v') w = test μ β R g y v w - test μ β R g y v' w := by
  unfold test
  rw [← integral_sub (integrable μ β hR g y v w) (integrable μ β hR g y v' w)]
  simp only [inner_sub_left, mul_sub]

theorem sub_right (hR : IsType R) (g : GroupO N) (y : Square L) (v w w' : W μ β) :
    test μ β R g y v (w-w') = test μ β R g y v w - test μ β R g y v w' := by
  unfold test
  rw [← integral_sub (integrable μ β hR g y v w) (integrable μ β hR g y v w')]
  simp only [map_sub, inner_sub_right, mul_sub]

theorem difference (hR : IsType R) (g : GroupO N) (y : Square L) (v v' w w' : W μ β) :
    ‖test μ β R g y v w - test μ β R g y v' w'‖ ≤
      ‖v-v'‖ * ‖w‖ + ‖v'‖ * ‖w-w'‖ := by
  have he : test μ β R g y v w - test μ β R g y v' w' =
      test μ β R g y (v-v') w + test μ β R g y v' (w-w') := by
    rw [sub_left μ β hR, sub_right μ β hR]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (bound μ β hR g y _ _) (bound μ β hR g y _ _))

theorem truncate (hR : IsType R) (g : GroupO N) (y : Square L)
    (F : C(Pair N L,ℝ)) {S : Set (Pair N L)} (hS : MeasurableSet S)
    (hd : ∀ h : H N, ∀ z ∈ S, (z.1,Copy.combined (g*h.val) y z.2) ∉ S) :
    ‖test μ β R g y (lift μ β F) (lift μ β F)‖ ≤
      2 * ‖lift μ β F‖ * Real.sqrt (∫ z in Sᶜ, F z ^ 2 ∂law μ β) := by
  have hz : test μ β R g y (cut μ β F hS) (cut μ β F hS) = 0 := by
    unfold test
    simp only [inner_U_cut μ β F hS F hS _ y (hd _), mul_zero, integral_zero]
  have he := difference μ β hR g y (lift μ β F) (cut μ β F hS) (lift μ β F) (cut μ β F hS)
  rw [hz,sub_zero] at he
  rw [← error_sq μ β F hS, Real.sqrt_sq (norm_nonneg _)]
  refine he.trans ?_
  have hc := mul_le_mul_of_nonneg_right (cut_le μ β F hS) (norm_nonneg (lift μ β F - cut μ β F hS))
  linarith only [hc]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Unitary
end
