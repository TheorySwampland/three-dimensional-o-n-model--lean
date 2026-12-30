module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Tilt
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Tilt.Around.Rotation
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Tilt.Around.Rotation

/-! Longitudinal translation preserves the thermal half-step.
Its square is the positive transfer followed by one translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Tilt

open Equator.Loop.Time
open Light.Slab
open Light.Slab.Tilt (rowShift_one rot rot_apply prod_rotate)
open StatisticalMechanics.Cylinder Matrix

variable (β : Length.Band) (n : ℕ) (L b : ℕ+)

private theorem vertical_rot (k : ℤ) (x : Layer n L b) :
    Skew.vertical (w n) (edge β n) (rot n L b k x) = Skew.vertical (w n) (edge β n) x := by
  simp only [Skew.vertical, rot_apply]
  exact prod_rotate L k (fun j => ∏ z, w n (x j z) * edge β n (x j z) (x j (z+1)))

private theorem across_rot (k : ℤ) (x y : Layer n L b) :
    Skew.across (edge β n) (rot n L b k x) (rot n L b k y) = Skew.across (edge β n) x y := by
  simp only [Skew.across, rot_apply, add_sub_right_comm]
  exact prod_rotate L k (fun j => ∏ z, Skew.link (edge β n) (x j z) (x (j+1) z) (y j z))

theorem half_rot (k : ℤ) (x y : Layer n L b) :
    half β n L b (rot n L b k x) (rot n L b k y) = half β n L b x y := by
  simp only [half, Skew.Q, Matrix.of_apply, vertical_rot, across_rot]

private theorem edge_comm (x y : Angular.Bits n) : edge β n x y = edge β n y x :=
  Skew.edge_symm _ _ x y

private theorem across_turn (x y : Layer n L b) :
    Skew.across (edge β n) (rot n L b 1 y) x = Skew.across (edge β n) x y := by
  have h₁ : (∏ j : Fin L.val, ∏ z : Fin b.val, edge β n (y (j-1) z) (x j z)) =
      ∏ j : Fin L.val, ∏ z : Fin b.val, edge β n (x (j+1) z) (y j z) := by
    calc
      _ = ∏ j : Fin L.val, ∏ z : Fin b.val, edge β n (y (j+1-1) z) (x (j+1) z) :=
        (Skew.prod_shift (fun j : Fin L.val => ∏ z, edge β n (y (j-1) z) (x j z))).symm
      _ = _ := by
        simp only [add_sub_cancel_right]
        exact Finset.prod_congr rfl fun j _ =>
          Finset.prod_congr rfl fun z _ => edge_comm β n _ _
  have h₂ : (∏ j : Fin L.val, ∏ z : Fin b.val, edge β n (y j z) (x j z)) =
      ∏ j : Fin L.val, ∏ z : Fin b.val, edge β n (x j z) (y j z) :=
    Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun z _ => edge_comm β n _ _
  simp only [Skew.across, Skew.link, rot_apply, rowShift_one, add_sub_cancel_right,
    Finset.prod_mul_distrib]
  rw [h₁, h₂, mul_comm]

theorem half_turn (x y : Layer n L b) :
    half β n L b x y = half β n L b (rot n L b 1 y) x := by
  simp only [half, Skew.Q, Matrix.of_apply, vertical_rot, across_turn]
  rw [mul_comm (Skew.vertical (w n) (edge β n) x)]

theorem half_sq_apply (x y : Layer n L b) :
    ((half β n L b).map Complex.ofRealHom ^ 2) x y =
      transfer β n L b x (rot n L b 1 y) := by
  rw [pow_two, ← Matrix.map_mul, transfer]
  change (((half β n L b * half β n L b) x y : ℝ) : ℂ) =
    (((half β n L b * (half β n L b)ᵀ) x (rot n L b 1 y) : ℝ) : ℂ)
  apply congrArg Complex.ofReal
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun z _ =>
    congrArg (half β n L b x z * ·) (half_turn β n L b z y)

/-- The real angled half-step kernel acting over the complex numbers. -/
abbrev halfMap := (half β n L b).map Complex.ofRealHom

theorem halfMap_rot (k : ℤ) (x y : Layer n L b) :
    halfMap β n L b (rot n L b k x) (rot n L b k y) = halfMap β n L b x y :=
  congrArg Complex.ofReal (half_rot β n L b k x y)

theorem halfMap_turn (x y : Layer n L b) :
    halfMap β n L b x y = halfMap β n L b (rot n L b 1 y) x :=
  congrArg Complex.ofReal (half_turn β n L b x y)

theorem halfMap_star (x y : Layer n L b) :
    star (halfMap β n L b x y) = halfMap β n L b x y := by
  change star ((half β n L b x y : ℝ) : ℂ) = _
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Tilt
end
