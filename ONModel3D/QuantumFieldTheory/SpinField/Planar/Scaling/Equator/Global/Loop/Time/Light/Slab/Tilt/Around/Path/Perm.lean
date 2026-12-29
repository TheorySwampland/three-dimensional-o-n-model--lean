module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Tilt.Around.Rotation
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Tactic.Abel

/-! # Matrix implementation of longitudinal translations -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Tilt

open Matrix
open scoped Matrix.Norms.L2Operator

variable (n : ℕ) (L b : ℕ+)

theorem rowShift_add (a c : ℤ) : rowShift L (a+c) = rowShift L a + rowShift L c := by
  simp [rowShift]

theorem rot_add (a c : ℤ) (x : Layer n L b) :
    rot n L b a (rot n L b c x) = rot n L b (a+c) x := by
  funext j z
  simp only [rot_apply, rowShift_add]
  rw [show j - rowShift L a - rowShift L c = j - (rowShift L a + rowShift L c) by abel]

@[simp] theorem rot_zero (x : Layer n L b) : rot n L b 0 x = x := by
  funext j z
  simp [rot_apply, rowShift]

theorem rot_symm (k : ℤ) (x : Layer n L b) :
    (rot n L b k).symm x = rot n L b (-k) x := by
  apply (rot n L b k).injective
  rw [Equiv.apply_symm_apply, rot_add, add_neg_cancel, rot_zero]

/-- Matrix whose column at `y` is the basis vector at the translated `y`. -/
def perm (k : ℤ) : Matrix (Layer n L b) (Layer n L b) ℂ :=
  (rot n L b k).symm.toPEquiv.toMatrix

theorem perm_apply (k : ℤ) (x y : Layer n L b) :
    perm n L b k x y = if x = rot n L b k y then 1 else 0 := by
  by_cases h : x = rot n L b k y
  · subst x
    simp [perm]
  · have h' : y ≠ (rot n L b k).symm x := by
      intro he
      exact h (((rot n L b k).eq_symm_apply.mp he).symm)
    simp [perm, h, h'.symm]

theorem mul_perm_apply (k : ℤ) (A : Matrix (Layer n L b) (Layer n L b) ℂ)
    (x y : Layer n L b) : (A * perm n L b k) x y = A x (rot n L b k y) := by
  rw [perm, PEquiv.mul_toMatrix_toPEquiv]
  rfl

theorem perm_mul_apply (k : ℤ) (A : Matrix (Layer n L b) (Layer n L b) ℂ)
    (x y : Layer n L b) : (perm n L b k * A) x y = A (rot n L b (-k) x) y := by
  rw [perm, PEquiv.toMatrix_toPEquiv_mul, Matrix.submatrix_apply, rot_symm]
  rfl

@[simp] theorem perm_zero : perm n L b 0 = 1 := by
  ext x y
  rw [perm_apply, rot_zero, Matrix.one_apply]

theorem perm_add (a c : ℤ) : perm n L b (a+c) = perm n L b a * perm n L b c := by
  ext x y
  rw [mul_perm_apply, perm_apply, perm_apply, rot_add]

theorem perm_star (k : ℤ) : star (perm n L b k) = perm n L b (-k) := by
  ext x y
  change star (perm n L b k y x) = perm n L b (-k) x y
  rw [perm_apply, perm_apply, ← rot_symm]
  have h : y = rot n L b k x ↔ x = (rot n L b k).symm y :=
    eq_comm.trans (rot n L b k).eq_symm_apply.symm
  simp only [h]
  split <;> simp

theorem perm_unitary (k : ℤ) : perm n L b k ∈ unitary (Matrix (Layer n L b) (Layer n L b) ℂ) := by
  rw [Unitary.mem_iff, perm_star, ← perm_add, ← perm_add, neg_add_cancel, add_neg_cancel, perm_zero]
  exact ⟨rfl, rfl⟩

theorem perm_norm_le (k : ℤ) : ‖perm n L b k‖ ≤ 1 :=
  (CStarRing.norm_of_mem_unitary (perm_unitary n L b k)).le

theorem perm_pow (d : ℕ) : perm n L b 1 ^ d = perm n L b (d : ℤ) := by
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ, ih, ← perm_add, Nat.cast_succ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Tilt
end
