module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Tilt.Around.Path.Flip

/-! # Even powers of the angled half-step kernel -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Tilt

open scoped Matrix.Norms.L2Operator

variable (n : ℕ) (L b : ℕ+)

theorem halfMap_commute_perm (k : ℤ) : Commute (halfMap n L b) (perm n L b k) := by
  show halfMap n L b * perm n L b k = perm n L b k * halfMap n L b
  ext x y
  rw [mul_perm_apply, perm_mul_apply, ← halfMap_rot n L b k (rot n L b (-k) x) y,
    rot_add, add_neg_cancel, rot_zero]

theorem halfMap_sq : halfMap n L b ^ 2 = transfer n L b * perm n L b 1 := by
  ext x y
  rw [mul_perm_apply]
  exact half_sq_apply n L b x y

theorem transfer_commute_perm (k : ℤ) : Commute (transfer n L b) (perm n L b k) := by
  have htransfer : transfer n L b = halfMap n L b ^ 2 * perm n L b (-1) := by
    rw [halfMap_sq, mul_assoc, ← perm_add, add_neg_cancel, perm_zero, mul_one]
  have hperm : Commute (perm n L b (-1)) (perm n L b k) := by
    show perm n L b (-1) * perm n L b k = perm n L b k * perm n L b (-1)
    rw [← perm_add, ← perm_add, add_comm (-1 : ℤ) k]
  rw [htransfer]
  exact ((halfMap_commute_perm n L b k).pow_left 2).mul_left hperm

/-- Each two half-steps supply one positive transfer and one longitudinal
translation. -/
theorem halfMap_even_pow (d : ℕ) :
    halfMap n L b ^ (2*d) = transfer n L b ^ d * perm n L b (d : ℤ) := by
  rw [pow_mul, halfMap_sq, (transfer_commute_perm n L b 1).mul_pow, perm_pow]

theorem halfMap_even_norm (d : ℕ) :
    ‖halfMap n L b ^ (2*d)‖ = ‖transfer n L b ^ d‖ := by
  rw [halfMap_even_pow]
  exact CStarRing.norm_mul_mem_unitary _ (perm_unitary n L b (d : ℤ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Tilt
end
