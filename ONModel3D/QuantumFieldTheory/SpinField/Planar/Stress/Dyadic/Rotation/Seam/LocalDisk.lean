module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Margin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Angular.Definition

/-! # Separation for coordinate interpolation across a real chart -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Seam

open Real QFTInfra.Foundation
open Shear (gamma Gap Regular)

variable {N R η θ s : ℝ} {t j : Fin 3} {n : ℕ} {x : Config 2 n}

/-- At the magnetic cutoff, one fourth of the angular margin already
exceeds the minimal separation needed by the complex coordinate disk. -/
theorem cutoff_margin (hn : 2000 ≤ N) (hr : exp (N^200) ≤ R)
    (hη : Angular.cutoff R ≤ η) : 4 * R^(-(1/8:ℝ)) ≤ (gamma N / 4)*η := by
  have hp : 0 < N := by linarith only [hn]
  have hr₀ := (exp_pos _).trans_le hr
  have he : 16*N^120 ≤ R^(1/40:ℝ) := by
    rw [rpow_def_of_pos hr₀]
    linarith only [add_one_le_exp (log R * (1/40)), (le_log_iff_exp_le hr₀).mpr hr,
      Harmonic.decay_order hn (by decide : 120 < 200), show 0 ≤ N^120 by positivity]
  have hγ : gamma N / 4 = 1/(4*N^120) := by unfold gamma; field_simp
  rw [hγ, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  refine le_trans ?_ hη
  rw [show 4 * R^(-(1/8:ℝ)) * (4*N^120) = 16*N^120 * R^(-(1/8:ℝ)) by ring]
  refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ R^(-(1/8:ℝ)))).trans_eq ?_
  rw [← rpow_add hr₀, show (1/40:ℝ)+ -(1/8) = -(1/10) by norm_num, Angular.cutoff]

theorem local_separated (h : t ≠ j) (hn : 2000 ≤ N) (σ : Bool)
    (hx : Gap t j η x)
    (hθ : Regular (if σ then j else t) (if σ then t else j) (gamma N/2) (Shear.rotate h θ x))
    (hs : |s-θ| ≤ 2*(N^121)⁻¹) :
    Separated (if σ then j else t) ((gamma N/4)*η) (Shear.rotate h s x) := by
  have hp : 0 < N := by linarith only [hn]
  have ht : Gap (if σ then j else t) (if σ then t else j) η (Shear.rotate h s x) := by
    cases σ
    · exact hx.rotate h s
    · intro i k hik
      change η ≤ Shear.projection j t _
      rw [Shear.projection_swap]
      exact hx.rotate h s i k hik
  intro i k hik
  exact (mul_le_mul_of_nonneg_left (ht i k hik)
    (by unfold gamma; positivity : 0 ≤ gamma N / 4)).trans
      (Shear.regular_local h hn σ hθ hs i k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Seam
end
