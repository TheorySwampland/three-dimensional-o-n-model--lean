module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Mix.Upper
public import UniqueCFT.Entropy.WordPurifies
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Ring

/-! Multiplying each mutual information by the mass of the vector
extends the reading to all vectors, including zero. For a finite
pair the unnormalized spectral entropies have one mass correction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Mix

open Filter Real
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {x : H} {a : ℝ}

def direction (x : H) : H := (‖x‖ : ℂ)⁻¹ • x

theorem norm_direction (hx : x ≠ 0) : ‖direction x‖ = 1 :=
  norm_smul_inv_norm hx

theorem direction_unit (hx : ‖x‖ = 1) : direction x = x := by
  simp [direction,hx]

theorem direction_smul (ha : 0 < a) (x : H) : direction ((a:ℂ) • x) = direction x := by
  rw [direction,direction,norm_smul,Complex.norm_real,Real.norm_of_nonneg ha.le,
    Complex.ofReal_mul,mul_inv_rev,smul_smul,mul_assoc,inv_mul_cancel₀,mul_one]
  exact_mod_cast ha.ne'

theorem expect_smul (a : ℝ) (x : H) (T : H →L[ℂ] H) :
    expect ((a:ℂ) • x) T = (a:ℂ)^2 * expect x T := by
  rw [expect_apply,expect_apply,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  ring

variable [CompleteSpace H] {A F P : VonNeumannAlgebra H}

private theorem weight_smul {m : ℕ} (R : Spectrum A (Fin m)) (a : ℝ) (x : H) (i : Fin m) :
    R.weights ((a:ℂ) • x) i = a^2 * R.weights x i := by
  apply Complex.ofReal_injective
  simp only [Spectrum.weights,← Ray.expect_eq,expect_smul,Complex.ofReal_mul,Complex.ofReal_pow]

theorem entropy_smul (hA : Factor A) (x : H) (a : ℝ) :
    factorEntropy ((a:ℂ) • x) A =
      ‖x‖^2 * negMulLog (a^2) + a^2 * factorEntropy x A := by
  obtain ⟨_,R,hR⟩ := hA.exists_diagonal x
  have hs : R.Diagonal ((a:ℂ) • x) := by
    intro T hT
    rw [expect_smul,hR _ hT,Spectrum.mix_apply,Spectrum.mix_apply,Finset.mul_sum]
    simp only [weight_smul,Complex.ofReal_mul,Complex.ofReal_pow,mul_assoc]
  have he (z : H) : R.entropy z = ∑ i, negMulLog (R.weights z i) := by
    simp [Spectrum.entropy,negMulLog]
  rw [hs.factor_eq,hR.factor_eq,he,he]
  simp only [weight_smul,negMulLog_mul,Finset.sum_add_distrib,← Finset.sum_mul,
    ← Finset.mul_sum,weights_sum]

private theorem entropy_direction (hA : Factor A) (x : H) :
    factorEntropy x A = negMulLog (‖x‖^2) + ‖x‖^2 * factorEntropy (direction x) A := by
  by_cases hx : x = 0
  · obtain ⟨_,_,h₀⟩ := hA.exists_diagonal (0:H)
    simp [hx,h₀.factor_eq,Spectrum.entropy,Spectrum.weights,Ray.weight]
  have he := entropy_smul hA (direction x) ‖x‖
  have hm : (‖x‖ : ℂ) • direction x = x :=
    smul_inv_smul₀ (by exact_mod_cast (norm_ne_zero_iff.mpr hx)) _
  rw [hm,norm_direction hx,one_pow,one_mul] at he
  exact he

def value (F P : VonNeumannAlgebra H) (x : H) : ℝ :=
  ‖x‖^2 * mutualInfo (direction x) F P

theorem value_unit (hx : ‖x‖ = 1) (F P : VonNeumannAlgebra H) :
    value F P x = mutualInfo x F P := by
  rw [value,direction_unit hx,hx,one_pow,one_mul]

theorem value_zero (F P : VonNeumannAlgebra H) : value F P 0 = 0 := by simp [value]

theorem value_smul (F P : VonNeumannAlgebra H) (ha : 0 < a) (x : H) :
    value F P ((a:ℂ) • x) = a^2 * value F P x := by
  rw [value,value,direction_smul ha,norm_smul,Complex.norm_real,Real.norm_of_nonneg ha.le,
    mul_pow,mul_assoc]

theorem value_finite [Nontrivial H] (hf : Factor F) (hp : Factor P) (ha : Apart F P) (x : H) :
    value F P x =
      factorEntropy x F + factorEntropy x P - factorEntropy x (join F P) - negMulLog (‖x‖^2) := by
  by_cases hx : x = 0
  · have h₀ (A : VonNeumannAlgebra H) (hA : Factor A) : factorEntropy 0 A = 0 := by
      rw [entropy_direction hA (0:H)]
      simp
    simp [hx,h₀ F hf,h₀ P hp,h₀ _ (hf.join_factor hp ha),value_zero]
  rw [value,mutual_eq_entropy (norm_direction hx) hf hp ha,entropy_direction hf x,
    entropy_direction hp x,entropy_direction (hf.join_factor hp ha) x]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Mix
end
