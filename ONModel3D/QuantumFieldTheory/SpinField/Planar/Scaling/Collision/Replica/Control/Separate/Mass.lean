module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Series
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Star.Mass.Series
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Flip

/-! Supermultiplicativity of the two-layer vacuum under nonnegative
vertical fields. Average the two orientations of the second field
before using the Ginibre comparison. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica

open NonGaussian.Bridge Sector
open Collision.Group (mix)

variable {I E : Type} [Fintype I] [Fintype E] (g : Graph I E)

private theorem vacuum_pair (c d a b : I → ℕ) :
    residual g 1 c d ^ 2 * residual g 1 a b ^ 2 +
    residual g 1 c d ^ 2 * residual g 1 b a ^ 2 ≤
    Group.Pair.joint g c d c d a b + Group.Pair.joint g c d c d b a := by
  have h := pow_le_pow_left₀ (mul_nonneg (residual_nonneg ..) (residual_nonneg ..))
    (Group.both g c d a b) 2
  rw [mul_pow] at h
  rw [residual_comm g 1 b a, Group.Pair.joint, Group.Pair.joint]
  linarith only [h, sq_nonneg (residual g 1 (c+a) (d+b) - residual g 1 (c+b) (d+a))]

theorem mass_mul_le (v w : I → ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    mass g v * mass g w ≤ mass g (v+w) := by
  rw [mass_add_mix g v w]
  calc
    _ = mix v (fun c d => mix w (fun a b =>
        residual g 1 c d ^ 2 * residual g 1 a b ^ 2)) := by
      simp only [mass_mix, Group.mix_const_mul, Group.mix_mul_const]
    _ ≤ _ := Star.mixed_le hv hw (fun _ _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun c d => abs_joint_le_one g c d c d) (vacuum_pair g)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica
