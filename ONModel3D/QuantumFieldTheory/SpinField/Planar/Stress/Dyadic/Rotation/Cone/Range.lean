module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Interval

/-! # The working range with slack for the geometric separation estimates -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone

open Real

variable {C R A γ η N : ℝ} {z t x y : ℂ}

/-- The inequalities tolerate a factor two in the slope threshold and a
factor four in the minimal separation. -/
theorem working_range (hN : 64 ≤ N) (hR : exp (N^200) ≤ R)
    (hb : |z.im| ≤ 4*N^16) (hη : R ^ (-(1/10:ℝ))/4 ≤ η) (hη' : η ≤ 1) :
    Range 3 R ((N^120)⁻¹/2) η z := by
  have hn : 1 ≤ N := by linarith
  have hr := (exp_pos _).trans_le hR
  have hu : (N^120)⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).mpr (one_le_pow₀ hn)
  have hh : 0 < η := lt_of_lt_of_le (by positivity) hη
  refine ⟨by norm_num, hr, by positivity, by linarith, hh, hη', correction hN hR hb, ?_⟩
  have hp : 64*N^120 ≤ log R := by
    calc
      _ ≤ N * N^120 := mul_le_mul_of_nonneg_right hN (by positivity)
      _ = N^121 := by ring
      _ ≤ N^200 := pow_le_pow_right₀ (by linarith) (by decide)
      _ ≤ _ := (Real.le_log_iff_exp_le hr).mpr hR
  have h₁ := pow_le_pow_right₀ hn (show 16 ≤ 120 by decide)
  have h₂ := le_self_pow₀ hn (by decide : (120:ℕ) ≠ 0)
  have h₃ : exp (-(N^120)) ≤ (N^120)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) (by linarith only [add_one_le_exp (N^120)])
  have h₄ : R ^ (-(1/10:ℝ)) ≤ 4 * η := by linarith
  have ht : 512 ≤ R * (N^120)⁻¹ * (4*η) * exp (-|z.im|) := by
    calc
      _ ≤ exp (log R - N^120 + log R * -(1/10) - |z.im|) := by
        linarith only [hN,hp,hb,h₁,h₂,add_one_le_exp (log R - N^120 + log R * -(1/10) - |z.im|)]
      _ = R * exp (-(N^120)) * R ^ (-(1/10:ℝ)) * exp (-|z.im|) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, exp_add, exp_add, exp_add,
          exp_log hr, Real.rpow_def_of_pos hr]
      _ ≤ _ := by gcongr
  linarith only [ht]

theorem Range.slope (h : Range C R γ η z) (hg : Gap γ η z t x y) :
    2 * (reserve R γ η z.im : ℝ) ≤ R * ((time z.re t x).re * exp (-|z.im|)/4) :=
  reserve_le h.hR.le h.hγ.le h.hη.le _ hg.time

theorem Range.leg_nonneg (h : Range C R γ η z) (hA : 0 ≤ A) :
    0 ≤ leg A γ η z.im := by
  have hγ := h.hγ
  have hη := h.hη
  unfold leg
  positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone
end
