module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.LocalDisk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Range

/-! # Simultaneous heat and interpolation parameters -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Seam

open Real
open Shear (gamma)
variable {N R η : ℝ}

/-- Halving the two parameters preserves the same product used by
`local_separated`. The interpolation threshold and the low-energy range
then hold simultaneously. -/
theorem coordinate_range (hn : 2000 ≤ N) (hr : exp (N^200) ≤ R)
    (hη : Angular.cutoff R ≤ η) (hu : η ≤ 1) :
    4 * R^(-(1/8:ℝ)) ≤ (gamma N/2)*(η/2) ∧
      ∀ z : ℂ, |z.im| ≤ 4*N^16 → Cone.Range 3 R (gamma N/2) (η/2) z := by
  have hp := (exp_pos _).trans_le hr
  constructor
  · exact (cutoff_margin hn hr hη).trans_eq (by ring)
  intro z hz
  apply Cone.working_range (by linarith only [hn] : 64 ≤ N) hr hz
  · unfold Angular.cutoff at hη
    linarith only [hη, show 0 < R^(-(1/10:ℝ)) by positivity]
  · linarith only [hu]

theorem curve_scale (hn : 2000 ≤ N) (hr : exp (N^200) ≤ R) :
    Angular.cutoff R ≤ exp (-(2*N^6)) := by
  have hp := (exp_pos _).trans_le hr
  have h₁ : 1 ≤ N := by linarith only [hn]
  rw [Angular.cutoff, rpow_def_of_pos hp, exp_le_exp]
  linarith only [(le_log_iff_exp_le hp).mpr hr, one_le_pow₀ (n:=6) h₁,
    Harmonic.decay_order hn (by decide : 6 < 200)]

/-- On the two comparison curves the same heat reservation works for
the complex shear and the lattice interpolation. -/
theorem curve_range (hn : 2000 ≤ N) (hr : exp (N^200) ≤ R) :
    4 * R^(-(1/8:ℝ)) ≤ (gamma N/2)*(exp (-(2*N^6))/2) ∧
    (gamma N/2)*(exp (-(2*N^6))/2) ≤ exp (-(2*N^6)) ∧
    Cone.Range 3 R (gamma N/2) (exp (-(2*N^6))/2) 0 := by
  have h₁ : 1 ≤ N := by linarith only [hn]
  obtain ⟨hx,hu⟩ := coordinate_range hn hr (curve_scale hn hr)
    (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  refine ⟨hx, ?_, hu 0 (by rw [Complex.zero_im,abs_zero]; positivity)⟩
  have hγ : gamma N ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h₁)
  linarith only [mul_le_mul_of_nonneg_right hγ (exp_pos (-(2*N^6))).le,exp_pos (-(2*N^6))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Seam
end
