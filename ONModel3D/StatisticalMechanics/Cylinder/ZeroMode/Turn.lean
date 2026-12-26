module

public import ONModel3D.StatisticalMechanics.Cylinder.ZeroMode.Rotation
import Mathlib.Tactic

/-! The angular displacement and its inverse preserve the flat reference measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.ZeroMode

open MeasureTheory Rotor Restriction
open scoped Matrix Topology NNReal ENNReal

variable {N : ℕ+} {ρ : ℝ} {r R : ℕ}

/-- Translate the transverse coordinate, then apply the stabilizer rotation. -/
def turn (g : H N) (x z : Field N) : Field N := rotate g (z - x)

def undo (g : H N) (x z : Field N) : Field N := rotate g⁻¹ z + x

def affine (g : H N) (x z : Field N) : Field N := rotate g z + x

theorem turn_undo (g : H N) (x z : Field N) : turn g x (undo g x z) = z := by
  rw [turn, undo, add_sub_cancel_right, rotate_rotate_inv]

theorem undo_turn (g : H N) (x z : Field N) : undo g x (turn g x z) = z := by
  rw [undo, turn, rotate_inv, sub_add_cancel]

theorem turn_eq_affine (g : H N) (x z : Field N) :
    turn g x z = affine g (-rotate g x) z := by
  rw [turn, rotate_sub, sub_eq_add_neg, affine]

theorem affine_eq_undo (g : H N) (x z : Field N) : affine g x z = undo g⁻¹ x z := by
  rw [undo, inv_inv, affine]

theorem continuous_turn (g : H N) (x : Field N) : Continuous (turn g x) :=
  (continuous_rotate g).comp (continuous_id.sub continuous_const)

theorem continuous_undo (g : H N) (x : Field N) : Continuous (undo g x) :=
  (continuous_rotate g⁻¹).add continuous_const

theorem continuous_affine (g : H N) (x : Field N) : Continuous (affine g x) :=
  (continuous_rotate g).add continuous_const

theorem turn_preserving (g : H N) (x : Field N) : MeasurePreserving (turn g x) volume volume :=
  (rotate_preserving g).comp (measurePreserving_sub_right volume x)

theorem undo_preserving (g : H N) (x : Field N) : MeasurePreserving (undo g x) volume volume :=
  (measurePreserving_add_right volume x).comp (rotate_preserving g⁻¹)

theorem affine_preserving (g : H N) (x : Field N) : MeasurePreserving (affine g x) volume volume :=
  (measurePreserving_add_right volume x).comp (rotate_preserving g)

def action (g : H N) (x : Field N) : Field N ≃ₜ Field N where
  toFun := turn g x
  invFun := undo g x
  left_inv := undo_turn g x
  right_inv := turn_undo g x
  continuous_toFun := continuous_turn g x
  continuous_invFun := continuous_undo g x

theorem integral_turn (g : H N) (x : Field N) (f : Field N → ℝ) :
    (∫ z, f (turn g x z)) = ∫ z, f z :=
  (turn_preserving g x).integral_comp (action g x).measurableEmbedding f

theorem integral_undo (g : H N) (x : Field N) (f : Field N → ℝ) :
    (∫ z, f (undo g x z)) = ∫ z, f z :=
  (undo_preserving g x).integral_comp (action g x).symm.measurableEmbedding f

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.ZeroMode
end
