module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Speed

/-! # Uniformity throughout the angular strip of height four times N¹⁶ -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone

open Real
variable {C R E p : ℝ}

variable {N b η : ℝ}

private theorem log_large (hN : 64 ≤ N) (hR : exp (N^200) ≤ R) :
    64*N^120 ≤ log R := by
  have hr := (exp_pos _).trans_le hR
  calc
    _ ≤ N * N^120 := mul_le_mul_of_nonneg_right hN (by positivity)
    _ = N^121 := by ring
    _ ≤ N^200 := pow_le_pow_right₀ (by linarith) (by decide)
    _ ≤ _ := (Real.le_log_iff_exp_le hr).mpr hR

theorem correction (hN : 64 ≤ N) (hR : exp (N^200) ≤ R) (hb : |b| ≤ 4*N^16) :
    3 * R ^ (-(1/2:ℝ)) * exp (2*|b|) ≤ 1/16 := by
  have hr := (exp_pos _).trans_le hR
  have hn : 1 ≤ N := by linarith
  have hp := log_large hN hR
  have h₁ := pow_le_pow_right₀ hn (show 16 ≤ 120 by decide)
  have h₂ := le_self_pow₀ hn (by decide : (120:ℕ) ≠ 0)
  rw [rpow_def_of_pos hr, mul_assoc, ← exp_add, show log R * -(1/2) + 2*|b| =
    -(log R / 2 - 2*|b|) by ring, Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (exp_pos _)]
  linarith only [hN,hp,hb,h₁,h₂,add_one_le_exp (log R/2 - 2*|b|)]

theorem heat_available (hN : 64 ≤ N) (hR : exp (N^200) ≤ R) (hb : |b| ≤ 4*N^16)
    (hη : R ^ (-(1/10:ℝ)) ≤ η) :
    64 ≤ R * (N^120)⁻¹ * η * exp (-|b|) := by
  have hr := (exp_pos _).trans_le hR
  have hn : 1 ≤ N := by linarith
  have hp := log_large hN hR
  have h₁ := pow_le_pow_right₀ hn (show 16 ≤ 120 by decide)
  have h₂ := le_self_pow₀ hn (by decide : (120:ℕ) ≠ 0)
  have h₃ : exp (-(N^120)) ≤ (N^120)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) (by linarith only [add_one_le_exp (N^120)])
  have h₄ : 0 < η := (Real.rpow_pos_of_pos hr _).trans_le hη
  calc
    _ ≤ exp (log R - N^120 + log R * -(1/10) - |b|) := by
      linarith only [hN,hp,hb,h₁,h₂,add_one_le_exp (log R - N^120 + log R * -(1/10) - |b|)]
    _ = R * exp (-(N^120)) * R ^ (-(1/10:ℝ)) * exp (-|b|) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, exp_add, exp_add, exp_add,
        exp_log hr, Real.rpow_def_of_pos hr]
    _ ≤ _ := by gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone
end
