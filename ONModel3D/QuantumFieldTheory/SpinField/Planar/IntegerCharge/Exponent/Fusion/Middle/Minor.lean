module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak.Space
import Mathlib.Tactic.Linarith

/-! The Gram determinant of the two moving vectors controls the mixed
minor against a fixed vector. Avoid division by a diagonal entry so that
the estimate also applies to zero vectors. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle

open Window (Bounded)

theorem minor {I : Type} {d : I → ℝ} {K : I → I → ℝ} (hk : Bounded d K) (x y w : I) :
    (K w x * K y y - K w y * K x y)^2 ≤
      K w w * K y y * (K x x * K y y - (K x y)^2) := by
  obtain ⟨E,_,_,_,v,hv⟩ := Weak.realize hk
  have h := real_inner_mul_inner_self_le (v w) (K y y • v x - K x y • v y)
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    hv, hk.symm y x] at h
  linarith only [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle
