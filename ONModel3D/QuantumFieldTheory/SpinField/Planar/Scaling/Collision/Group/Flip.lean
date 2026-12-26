module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Pair.Definition
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Blue

/-! Flip a neutral group on one sheet, as in xy-cft/stress/ring.md (3).
The cosine inequality controls the loss of the product by the crossings
of the flipped sheet. The residual groups retain their actual moments. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group

open NonGaussian.Bridge Sector StatisticalMechanics.PhaseDiagram XY
open XY.Current (monomial monomial_mul fourier_product fourier_product_lower)

variable {I E : Type} [Fintype I] [Fintype E] (g : NonGaussian.Bridge.Graph I E)

/-- The ordinary Ginibre cosine comparison keeps both orientations
of the second group, with all multiplicities unchanged. -/
theorem both (p n a b : I → ℕ) :
    residual g 1 p n * residual g 1 a b ≤
      (residual g 1 (p + a) (n + b) + residual g 1 (p + b) (n + a)) / 2 := by
  have h := fourier_product_lower g.charge g.nonneg
    (monomial evaluation p / monomial evaluation n)
    (monomial evaluation a / monomial evaluation b)
  rw [fourier_product, div_mul_div_comm, div_div_div_eq] at h
  rw [mul_comm]
  simpa only [residual_one, monomial_mul] using h

variable [DecidableEq I]

/-- After a negative leg in the added group is used in a crossing, that
group has a positive surplus. Extract one further crossing out of it. -/
theorem cross_le_twin (p n : I → ℕ) {a b : I → ℕ} (h : total b ≤ total a) :
    cross g 1 p n a b ≤ twin g p n a b := by
  rw [cross, twin]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases hj : b j = 0
  · simp only [hj, Nat.cast_zero, mul_zero, zero_mul, le_refl]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) (response_nonneg ..))
  rw [cross_comm, add_comm (p - Pi.single i 1), add_comm n]
  have ht := total_sub_single (Nat.pos_of_ne_zero hj)
  exact separate g (by omega)

/-- A product of two group moments is bounded by the joint moment plus
the cost of one crossing after reversing the neutral group. -/
theorem reverse (p n : I → ℕ) {a b : I → ℕ} (h : total a = total b) :
    residual g 1 p n * residual g 1 a b ≤
      residual g 1 (p + a) (n + b) + cross g 1 p n b a := by
  have hb := balanced g (p := p) (n := n) zero_le_one h.symm
  rw [residual_comm g 1 b a] at hb
  linarith only [hb, both g p n a b]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group
