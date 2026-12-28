module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Definition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A translation between two inversions gives the special map.
Its two local radial factors multiply to the exact denominator.
The algebra is valid even if the translated inverse is the pole. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect

open FirstZero.Ball (Away)
open Critical.Interaction (radius)
open QFTInfra.Foundation UniqueCFT
open UniqueCFT.Kelvin (positions)

variable {x : Point 2} {n : ℕ} {y : Config 2 n}

theorem denominator (hx : x ≠ 0) (b : Point 2) :
    sqLength (Kelvin.inv x - b) * sqLength x = specialDenom b x := by
  have hp := (sqLength_pos hx).ne'
  rw [specialDenom, Kelvin.inv, radius_sq]
  simp only [sqLength, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm x b] at *
  field_simp
  ring

theorem transform (hx : x ≠ 0) (b : Point 2) :
    specialMap b x = Kelvin.inv (Kelvin.inv x - b) := by
  rw [specialMap, ← denominator hx, mul_inv, mul_smul, smul_sub,
    inv_smul_smul₀ (sqLength_pos hx).ne', Kelvin.inv, Kelvin.inv, radius_sq, radius_sq]

theorem product (hy : Away y) (b : Point 2) (Δ : ℝ) :
    FirstZero.Ball.weight Δ (fun i => positions y i - b) * FirstZero.Ball.weight Δ y =
      ∏ i, specialDenom b (y i) ^ Δ := by
  have he (z : Point 2) : radius z ^ (2 * Δ) = sqLength z ^ Δ := by
    rw [← show radius z ^ 2 = sqLength z from radius_sq _]
    simpa using Real.rpow_natCast_mul (show 0 ≤ radius z from Real.sqrt_nonneg _) 2 Δ
  have hn (z : Point 2) : 0 ≤ sqLength z := (radius_sq z) ▸ sq_nonneg _
  rw [FirstZero.Ball.weight, FirstZero.Ball.weight, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [he, he, ← Real.mul_rpow (hn _) (hn _), ← denominator (hy i)]
  rfl

theorem cancel (hy : Away y) (Δ : ℝ) : FirstZero.Ball.weight Δ (positions y) * FirstZero.Ball.weight Δ y = 1 := by
  simpa [specialDenom, sqLength] using product hy 0 Δ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect
