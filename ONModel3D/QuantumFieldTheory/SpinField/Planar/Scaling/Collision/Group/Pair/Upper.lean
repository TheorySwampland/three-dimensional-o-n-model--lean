module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Pair.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Pair.Upper.Product
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Flip

/-! The two-sheet upper bound of stress/ring.md. The neutral case keeps
the vacuum and the one-surplus case keeps matching choices of one mark.
Larger imbalances force two crossings already on the first sheet. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Pair

open NonGaussian.Bridge Sector

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E)
  (p n s t : I → ℕ) {a b : I → ℕ}

private theorem cross_le_extra (h : total b ≤ total a) :
    cross g 1 p n a b * residual g 1 (s+a) (t+b) ≤ extra g p n s t a b :=
  mul_le_mul_of_nonneg_right
    (le_add_of_le_of_nonneg (cross_le_twin g p n h) (twice_nonneg ..)) (residual_nonneg ..)

private theorem small (h : total b ≤ total a) {U V : ℝ}
    (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hx : residual g 1 (p+a) (n+b) ≤ U + cross g 1 p n a b)
    (hy : residual g 1 (s+a) (t+b) ≤ V + cross g 1 s t a b)
    (hUV : U * V ≤ leading g p n s t a b + different g p n s t a b) :
    joint g p n s t a b ≤ leading g p n s t a b +
      (cost g p n s t a b + cost g s t p n a b) := by
  have he := mul_le_main (residual_nonneg ..) (residual_nonneg ..) hu hv
    (cross_nonneg ..) (cross_nonneg ..) hx hy
  rw [mul_comm _ (cross g 1 s t a b)] at he
  refine he.trans ((add_le_add hUV (add_le_add (cross_le_extra g p n s t h)
    (cross_le_extra g s t p n h))).trans ?_)
  unfold cost
  linarith only [flip_nonneg g p n s t a b,marked_nonneg g p n s t a b,
    flip_nonneg g s t p n a b,marked_nonneg g s t p n a b,different_nonneg g s t p n a b]

private theorem large (h : total b + 2 ≤ total a) :
    joint g p n s t a b ≤ extra g p n s t a b := by
  refine mul_le_mul_of_nonneg_right (le_add_of_nonneg_of_le (twin_nonneg ..) ?_)
    (residual_nonneg ..)
  by_cases he : total (p+a) = total (n+b)
  · rw [total_add,total_add] at he
    rw [residual_comm]
    exact separate_twice g (by omega)
  · rw [residual_unbalanced g he 1]
    exact twice_nonneg ..

/-- Charge balance, one surplus, and two or more surplus labels exhaust
the possibilities after orienting the marked group. -/
theorem upper (h : total b ≤ total a) :
    joint g p n s t a b ≤ leading g p n s t a b +
      (cost g p n s t a b + cost g s t p n a b) := by
  by_cases h₀ : total a = total b
  · refine small g p n s t h
      (mul_nonneg (residual_nonneg ..) (residual_nonneg ..))
      (mul_nonneg (residual_nonneg ..) (residual_nonneg ..))
      (balanced g zero_le_one h₀) (balanced g zero_le_one h₀) ?_
    rw [leading_even g p n s t h₀,empty,mul_mul_mul_comm,← sq]
    exact le_add_of_nonneg_right (different_nonneg ..)
  by_cases h₁ : total a = total b + 1
  · refine small g p n s t h (single_nonneg ..) (single_nonneg ..)
      (odd g zero_le_one h₁) (odd g zero_le_one h₁) ?_
    rw [leading_odd g p n s t h₁,single_mul_single]
  have h₂ : total b + 2 ≤ total a := by omega
  rw [leading_large g p n s t h₂,zero_add]
  exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
    (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (large g p n s t h₂)
      (flip_nonneg ..)) (marked_nonneg ..)) (different_nonneg ..)) (cost_nonneg ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Pair
