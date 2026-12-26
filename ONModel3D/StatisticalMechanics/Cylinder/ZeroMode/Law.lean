module

public import ONModel3D.StatisticalMechanics.Cylinder.ZeroMode.Geometric
import Mathlib.Tactic

/-! The mixed and diagonal zero-mode measures as normalized Gaussian laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.ZeroMode

open MeasureTheory Rotor Restriction
open scoped Matrix Topology NNReal ENNReal

variable {N : ℕ+} {ρ : ℝ} {r R : ℕ}

open FixedCenter.Four

theorem square_law (N : ℕ+) (hρ : 0 < ρ) (hr : 0 < r) :
    volume.withDensity (fun z : Field N => ENNReal.ofReal (amplitude ρ r z ^ 2)) =
      Noise.gaussian 0 (variance ρ r).toNNReal := by
  simp only [square hρ hr]
  exact (Mehler.pdf_density (variance_pos hρ hr) _).measure.symm

theorem mixed_law (N : ℕ+) (hρ : 0 < ρ) (hr : 0 < r) (hR : 0 < R) :
    volume.withDensity (fun z : Field N => ENNReal.ofReal (amplitude ρ r z * amplitude ρ R z)) =
      ENNReal.ofReal (mass N r R) • Noise.gaussian 0 (joint ρ r R).toNNReal := by
  ext A ha
  rw [(Mehler.pdf_density (joint_pos hρ hr hR) _).measure,
    withDensity_apply _ ha, smul_apply, smul_eq_mul, withDensity_apply _ ha,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  rw [geometric hρ hr hR, ENNReal.ofReal_mul (mass_pos N hr hR).le]

theorem mixed_integral (hρ : 0 < ρ) (hr : 0 < r) (hR : 0 < R) (f : Field N → ℝ) :
    (∫ z, amplitude ρ r z * amplitude ρ R z * f z) =
      mass N r R * ∫ z, f z ∂Noise.gaussian 0 (joint ρ r R).toNNReal := by
  rw [(Mehler.pdf_density (joint_pos hρ hr hR) _).integral, ← integral_const_mul]
  simp only [geometric hρ hr hR, mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.ZeroMode
end
