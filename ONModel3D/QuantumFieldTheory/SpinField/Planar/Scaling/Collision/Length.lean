module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Radial

/-! Relate the Euclidean radius of the problem to the existing radial coordinate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Critical.Interaction QFTInfra.Foundation NonGaussian.Harmonic

theorem radius_eq_length (x : Point 2) : radius x = Magnetic.length x := by
  rw [radius, ← Magnetic.length_sq, Real.sqrt_sq]
  exact norm_nonneg _

theorem radius_pos {x : Point 2} (hx : x ≠ 0) : 0 < radius x :=
  (Magnetic.length_pos hx).trans_eq (radius_eq_length _).symm

theorem norm_le_radius (x : Point 2) : ‖x‖ ≤ radius x := by
  rw [radius_eq_length]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  exact PiLp.norm_apply_le (WithLp.toLp 2 x) i

theorem radius_continuous : Continuous radius := by
  unfold radius
  fun_prop

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
