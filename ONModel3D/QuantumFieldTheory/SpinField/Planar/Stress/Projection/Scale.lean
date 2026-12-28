module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection

/-!
# The scalar multiplying the unnormalized lattice tensor

At the defining mesh the physical half-width is exactly `√2`. In the
physical range of parameters the fixed probe and the corresponding
entry of the raw face tensor therefore have the same sign.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical

theorem templateScale_eq (Δ B : ℝ) (z : Spacing → Spacing) (R : ℕ+) :
    templateScale Δ B z R =
      (3 * Δ / (8 * Real.pi * B)) * ((2 * Real.sqrt 2) ^ (2 * Δ - 3) / 2) *
        (z (inverseWidth R)).val ^ 2 / (R.val : ℝ) ^ 3 := by
  have hR : (R.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr R.pos.ne'
  have he : Real.sqrt 2 * (inverseWidth R).val * R.val = Real.sqrt 2 := by
    change Real.sqrt 2 * (R.val : ℝ)⁻¹ * R.val = Real.sqrt 2
    rw [mul_assoc, inv_mul_cancel₀ hR, mul_one]
  simp only [templateScale, he, inv_pow, div_eq_mul_inv]
  ring

theorem templateScale_pos {Δ B : ℝ} (hΔ : 0 < Δ) (hB : 0 < B)
    (z : Spacing → Spacing) (R : ℕ+) : 0 < templateScale Δ B z R := by
  have hz : 0 < (z (inverseWidth R)).val := (z (inverseWidth R)).property
  have hR : 0 < (R.val : ℝ) := Nat.cast_pos.mpr R.pos
  rw [templateScale_eq]
  positivity

theorem template_eq_face (Δ B : ℝ) (z : Spacing → Spacing) (R : ℕ+)
    (A : Tensor) (hA : A.IsSymm) :
    template Δ B z R A = templateScale Δ B z R •
      (fun σ => contraction A (Face.tensor R.val σ)) := by
  rw [template_eq_contraction Δ B z R _ hA]
  funext σ
  simp only [templateTensor, contraction, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
