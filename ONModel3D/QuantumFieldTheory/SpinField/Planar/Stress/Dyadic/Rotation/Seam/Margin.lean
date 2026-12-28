module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Axis

/-! # Stability of a prescribed time axis on a chart overlap -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Shear

open QFTInfra.Foundation

variable {t j : Fin 3} {n : ℕ} {x : Config 2 n} {θ s N : ℝ}

theorem local_margin (hN : 2000 ≤ N) : 2*(N^121)⁻¹ ≤ gamma N / 8 := by
  have hp : 0 < N := by linarith only [hN]
  rw [gamma, show 121 = 120+1 from rfl, pow_succ, mul_inv]
  have h : 16*N⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hp, one_mul]
    linarith only [hN]
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (N^120)⁻¹)]

/-- A prescribed time axis is still available across the whole overlap. -/
theorem regular_local (h : t ≠ j) (hN : 2000 ≤ N) (σ : Bool)
    (hr : Regular (if σ then j else t) (if σ then t else j)
      (gamma N / 2) (rotate h θ x)) (hs : |s-θ| ≤ 2*(N^121)⁻¹) :
    Regular (if σ then j else t) (if σ then t else j) (gamma N / 4) (rotate h s x) := by
  rw [show gamma N / 2 = 4*(gamma N / 8) by ring] at hr
  rw [show gamma N / 4 = 2*(gamma N / 8) by ring]
  cases σ
  · exact regular_near h hr (hs.trans (local_margin hN))
  · exact regular_near_swap h hr (hs.trans (local_margin hN))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Shear
end
