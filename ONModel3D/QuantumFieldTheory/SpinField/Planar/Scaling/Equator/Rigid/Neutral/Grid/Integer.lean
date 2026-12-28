module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Grid.Clear
import Mathlib.Tactic.Ring

/-! An integer test for two tuples related by inversion and
having unit product of radii after dividing by the common scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Grid

open Critical Critical.Interaction
open QFTInfra.Foundation (Config)
open UniqueCFT.Kelvin (positions)

variable {n R : ℕ} {x : Config 2 n} {X Y : Fin n → Site}

def lengthSq (z : Site) : ℤ := ∑ i, z i ^ 2

def Matching (R : ℕ) (X Y : Fin n → Site) : Prop :=
  Function.Injective X ∧
  (∏ i, lengthSq (X i)) = ((R:ℤ)^2)^n ∧
  ∀ i j, lengthSq (X i) * Y i j = (R:ℤ)^2 * X i j

theorem Lift.length (h : Lift R x X) (i : Fin n) :
    (lengthSq (X i) : ℝ) = (R:ℝ)^2 * radius (x i) ^ 2 := by
  rw [lengthSq, radius, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  push_cast
  simp only [h i, mul_pow, Finset.mul_sum]

theorem Lift.matching (h : Lift R x X) (hi : Lift R (positions x) Y)
    (hr : 0 < R) (hx : Surface x) : Matching R X Y := by
  have hr' := (Nat.cast_pos (α := ℝ)).mpr hr
  refine ⟨?_, ?_, ?_⟩
  · intro i j he
    apply hx.1
    funext k
    apply mul_left_cancel₀ hr'.ne'
    rw [← h, ← h, he]
  · apply Int.cast_injective (α := ℝ)
    push_cast
    simp only [h.length, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Finset.prod_pow]
    change ((R:ℝ)^2)^n * size x ^ 2 = _
    rw [hx.2, one_pow, mul_one]
  intro i j
  apply Int.cast_injective (α := ℝ)
  push_cast
  rw [h.length, hi, h]
  have hz : radius (x i) ^ 2 * positions x i j = x i j := by
    change radius (x i) ^ 2 * ((radius (x i) ^ 2)⁻¹ * x i j) = _
    exact mul_inv_cancel_left₀ (pow_ne_zero _ (Collision.radius_pos (hx.away i)).ne') _
  rw [mul_assoc, mul_left_comm (radius (x i) ^ 2), hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Grid
end
