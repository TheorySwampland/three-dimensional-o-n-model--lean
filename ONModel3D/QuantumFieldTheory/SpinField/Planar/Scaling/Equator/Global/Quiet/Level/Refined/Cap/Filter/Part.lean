module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Filter.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Real and imaginary parts for the conjugation of the disk.
A fixed left vector reads both components by real coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Filtered

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {x : H} {J : Conjugation H}

open scoped ComplexConjugate

def real (J : Conjugation H) (z : H) := (2:ℂ)⁻¹ • (z + J.act z)

def imag (J : Conjugation H) (z : H) := real J (-Complex.I • z)

theorem fixed (J : Conjugation H) (z : H) : J.act (real J z) = real J z := by
  rw [real,map_smulₛₗ,map_inv₀,map_ofNat,map_add,J.twice,add_comm]

theorem parts (J : Conjugation H) (z : H) :
    z = real J z + Complex.I • imag J z := by
  rw [imag,real,real,map_smulₛₗ,map_neg,Complex.conj_I,neg_neg,
    smul_comm Complex.I ((2:ℂ)⁻¹),smul_add Complex.I,smul_smul Complex.I,smul_smul Complex.I,
    mul_neg,Complex.I_mul_I,neg_neg,one_smul,neg_one_smul,
    ← smul_add,add_add_add_comm,add_neg_cancel,add_zero,← two_smul ℂ,
    inv_smul_smul₀ two_ne_zero]

theorem real_le (J : Conjugation H) (z : H) : ‖real J z‖ ≤ ‖z‖ := by
  rw [real,norm_smul,norm_inv,Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0:ℝ) ≤ 2⁻¹)).trans ?_
  rw [J.act.norm_map]
  exact le_of_eq (by ring)

theorem imag_le (J : Conjugation H) (z : H) : ‖imag J z‖ ≤ ‖z‖ := by
  refine (real_le J _).trans_eq ?_
  rw [norm_smul,norm_neg,Complex.norm_I,one_mul]

theorem real_inner (hx : J.act x = x) (z : H) :
    ⟪x,real J z⟫_ℂ = ((⟪x,z⟫_ℂ).re:ℂ) := by
  have he : ⟪x,J.act z⟫_ℂ = conj ⟪x,z⟫_ℂ := by
    rw [inner_conj_symm]
    have h := J.inner_eq x z
    rwa [hx] at h
  rw [real,inner_smul_right,inner_add_right,he,Complex.add_conj,
    Complex.ofReal_mul,Complex.ofReal_ofNat,inv_mul_cancel_left₀ two_ne_zero]

theorem imag_inner (hx : J.act x = x) (z : H) :
    ⟪x,imag J z⟫_ℂ = ((⟪x,z⟫_ℂ).im:ℂ) := by
  rw [imag,real_inner hx,inner_smul_right,neg_mul,Complex.neg_re,Complex.I_mul_re,neg_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Filtered
end
