module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Dose.Odd.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Scale

/-!
# Turning sources in every weakened graph

The perpendicular and antiparallel arrangements are bounded
by the aligned arrangement for every choice of the amplitudes.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose.Odd

open StatisticalMechanics Stiffness FixedCenter.Large.Wick
open MeasureTheory Filter
open scoped Topology InnerProductSpace


open Positive.Plane (axis axis_inner field field_inner matrix scaled attenuate)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (x y : E → V) {L : E → ℝ} {a b q : V → ℝ}

omit [Fintype V] [DecidableEq V] in
theorem axis_zero (a b : V → ℝ) (i : V) : field a b i 0 = a i := by
  rw [← axis_inner, real_inner_comm, field_inner]
  have h₀ : axis 0 (0 : Fin (2 : ℕ+)) = 1 := PiLp.single_eq_same _ _ _
  have h₁ : axis 0 (1 : Fin (2 : ℕ+)) = 0 :=
    PiLp.single_eq_of_ne 2 (show (1 : Fin (2 : ℕ+)) ≠ 0 by decide) _
  rw [h₀, h₁, mul_one, mul_zero, add_zero]

omit [Fintype V] [DecidableEq V] in
theorem axis_one (a b : V → ℝ) (i : V) : field a b i 1 = b i := by
  rw [← axis_inner, Positive.Plane.axis_field]

omit [Fintype V] [DecidableEq V] in
theorem axis_bound (ha : 0 ≤ a) (hb : 0 ≤ b) (i : V) (k : Fin (2 : ℕ+)) :
    |field a b i k| ≤ field (a+b) 0 i 0 := by
  rw [axis_zero, Pi.add_apply]
  have hp : k = 0 ∨ k = 1 := by revert k; decide
  rcases hp with rfl | rfl
  · rw [axis_zero, abs_of_nonneg (ha i)]
    exact le_add_of_nonneg_right (hb i)
  rw [axis_one, abs_of_nonneg (hb i)]
  exact le_add_of_nonneg_left (ha i)

theorem joint_le (hL : 0 ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b) (r : V → ℝ) :
    Predict.vacuum (matrix x y L) (field a b) r ≤
      Predict.vacuum (matrix x y L) (field (a+b) 0) r := by
  rw [Positive.Plane.vacuum_eq, Positive.Plane.vacuum_eq, Positive.Plane.attenuate_zero,
    Positive.Plane.attenuate_add, ← Positive.Plane.turnZ_half]
  exact mul_le_mul_of_nonneg_left (Positive.Plane.turnZ_le x y
    (Positive.Plane.scaled_nonneg x y hL r) (Positive.Plane.attenuate_nonneg ha r)
    (Positive.Plane.attenuate_nonneg hb r) _) (Predict.radius_nonneg r)

theorem negative_le (hL : 0 ≤ L) (ha : 0 ≤ a) (hq : 0 ≤ q) (r : V → ℝ) :
    Predict.vacuum (matrix x y L) (field (a-q) 0) r ≤
      Predict.vacuum (matrix x y L) (field (a+q) 0) r := by
  have h := Positive.Plane.turnZ_le x y (Positive.Plane.scaled_nonneg x y hL r)
    (Positive.Plane.attenuate_nonneg ha r) (Positive.Plane.attenuate_nonneg hq r) Real.pi
  have he : attenuate r (a-q) = attenuate r a - attenuate r q := by
    funext i
    simp [attenuate, mul_sub]
  rw [Positive.Plane.vacuum_eq, Positive.Plane.vacuum_eq, he,
    Positive.Plane.attenuate_zero, Positive.Plane.attenuate_add]
  refine mul_le_mul_of_nonneg_left ?_ (Predict.radius_nonneg _)
  simpa [Positive.Plane.turnZ, Positive.Plane.horizontal, Positive.Plane.vertical,
    sub_eq_add_neg] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose.Odd
end
