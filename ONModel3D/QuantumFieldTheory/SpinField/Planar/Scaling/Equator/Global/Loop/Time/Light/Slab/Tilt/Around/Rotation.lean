module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Tilt.Matrix

/-! # Longitudinal rotation of an angled transfer layer -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Tilt

open StatisticalMechanics.Cylinder Matrix

variable (n : ℕ) (L b : ℕ+)

/-- An integer displacement as a longitudinal layer index. -/
def rowShift (L : ℕ+) (k : ℤ) : Fin L.val :=
  (ZMod.finEquiv L.val).symm (k : ZMod L.val)

@[simp] theorem rowShift_one : rowShift L 1 = 1 := by
  simp [rowShift]

/-- Translation of a row by an integer number of longitudinal steps. -/
def rot (k : ℤ) : Layer n L b ≃ Layer n L b where
  toFun x j z := x (j - rowShift L k) z
  invFun x j z := x (j + rowShift L k) z
  left_inv x := by funext j z; simp
  right_inv x := by funext j z; simp

theorem rot_apply (k : ℤ) (x : Layer n L b) (j : Fin L.val) (z : Fin b.val) :
    rot n L b k x j z = x (j - rowShift L k) z :=
  rfl

private theorem prod_rotate (k : ℤ) (f : Fin L.val → ℝ) :
    (∏ j, f (j - rowShift L k)) = ∏ j, f j := by
  simpa only [Equiv.coe_addRight, sub_eq_add_neg] using
    Equiv.prod_comp (Equiv.addRight (-rowShift L k)) f

private theorem vertical_rot (k : ℤ) (x : Layer n L b) :
    Skew.vertical (w n) (edge n) (rot n L b k x) = Skew.vertical (w n) (edge n) x := by
  simp only [Skew.vertical, rot_apply]
  exact prod_rotate L k (fun j => ∏ z, w n (x j z) * edge n (x j z) (x j (z+1)))

private theorem across_rot (k : ℤ) (x y : Layer n L b) :
    Skew.across (edge n) (rot n L b k x) (rot n L b k y) = Skew.across (edge n) x y := by
  simp only [Skew.across, rot_apply, add_sub_right_comm]
  exact prod_rotate L k (fun j => ∏ z, Skew.link (edge n) (x j z) (x (j+1) z) (y j z))

theorem half_rot (k : ℤ) (x y : Layer n L b) :
    half n L b (rot n L b k x) (rot n L b k y) = half n L b x y := by
  simp only [half, Skew.Q, Matrix.of_apply, vertical_rot, across_rot]

private theorem edge_comm (x y : Angular.Bits n) : edge n x y = edge n y x :=
  Skew.edge_symm _ _ x y

private theorem across_turn (x y : Layer n L b) :
    Skew.across (edge n) (rot n L b 1 y) x = Skew.across (edge n) x y := by
  have h₁ : (∏ j : Fin L.val, ∏ z : Fin b.val, edge n (y (j-1) z) (x j z)) =
      ∏ j : Fin L.val, ∏ z : Fin b.val, edge n (x (j+1) z) (y j z) := by
    calc
      _ = ∏ j : Fin L.val, ∏ z : Fin b.val, edge n (y (j+1-1) z) (x (j+1) z) :=
        (Skew.prod_shift (fun j : Fin L.val => ∏ z, edge n (y (j-1) z) (x j z))).symm
      _ = _ := by
        simp only [add_sub_cancel_right]
        exact Finset.prod_congr rfl fun j _ =>
          Finset.prod_congr rfl fun z _ => edge_comm n _ _
  have h₂ : (∏ j : Fin L.val, ∏ z : Fin b.val, edge n (y j z) (x j z)) =
      ∏ j : Fin L.val, ∏ z : Fin b.val, edge n (x j z) (y j z) :=
    Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun z _ => edge_comm n _ _
  simp only [Skew.across, Skew.link, rot_apply, rowShift_one, add_sub_cancel_right,
    Finset.prod_mul_distrib]
  rw [h₁, h₂, mul_comm]

theorem half_turn (x y : Layer n L b) :
    half n L b x y = half n L b (rot n L b 1 y) x := by
  simp only [half, Skew.Q, Matrix.of_apply, vertical_rot, across_turn]
  rw [mul_comm (Skew.vertical (w n) (edge n) x)]

theorem half_sq_apply (x y : Layer n L b) :
    ((half n L b).map Complex.ofRealHom ^ 2) x y =
      transfer n L b x (rot n L b 1 y) := by
  rw [pow_two, ← Matrix.map_mul, transfer]
  change (((half n L b * half n L b) x y : ℝ) : ℂ) =
    (((half n L b * (half n L b)ᵀ) x (rot n L b 1 y) : ℝ) : ℂ)
  apply congrArg Complex.ofReal
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun z _ =>
    congrArg (half n L b x z * ·) (half_turn n L b z y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Tilt
end
