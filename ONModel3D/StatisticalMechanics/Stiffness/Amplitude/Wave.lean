module

public import ONModel3D.StatisticalMechanics.Stiffness.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardEnergyBasic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! Real and imaginary parts of the Fourier transform of a Schwartz function
are real tests. The negative Laplacian multiplies the momentum profile by the
squared length of the momentum in radians. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Amplitude

open MeasureTheory FourierTransform LineDeriv SchwartzMap QFTInfra.Foundation
open QuantumFieldTheory.SpinField QuantumFieldTheory.SpinField.OrderedPhase
open Critical (RealTest)
open scoped InnerProductSpace

/-- Momenta with the Euclidean norm, in full turns per unit length. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- The Fourier transform as a function of the physical coordinates. -/
def wave (φ : 𝓢(Space, ℂ)) : 𝓢(Point 2, ℂ) :=
  compCLMOfContinuousLinearEquiv ℝ (EuclideanSpace.equiv (Fin 3) ℝ).symm (𝓕 φ)

theorem wave_apply (φ : 𝓢(Space, ℂ)) (x : Point 2) : wave φ x = 𝓕 φ (WithLp.toLp 2 x) := rfl

/-- A real linear reading of the wave. -/
def part (L : ℂ →L[ℝ] ℝ) (φ : 𝓢(Space, ℂ)) : RealTest := (wave φ).postcompCLM L

theorem part_apply (L : ℂ →L[ℝ] ℝ) (φ : 𝓢(Space, ℂ)) (x : Point 2) :
    part L φ x = L (wave φ x) := rfl

/-- The momentum factor of one spatial derivative. -/
def slope (i : Fin 3) (φ : 𝓢(Space, ℂ)) : 𝓢(Space, ℂ) :=
  -(2 * Real.pi * Complex.I) • smulLeftCLM ℂ (inner ℝ · (EuclideanSpace.single i (1:ℝ))) φ

theorem slope_apply (i : Fin 3) (φ : 𝓢(Space, ℂ)) (p : Space) :
    slope i φ p = -(2 * Real.pi * Complex.I) * (p i * φ p) := by
  have h : (inner ℝ · (EuclideanSpace.single i (1:ℝ)) : Space → ℝ).HasTemperateGrowth := by
    fun_prop
  rw [slope, smul_apply, smulLeftCLM_apply_apply h, EuclideanSpace.inner_single_right]
  simp

theorem lineDeriv_wave (i : Fin 3) (φ : 𝓢(Space, ℂ)) :
    ∂_{(Pi.single i 1 : Point 2)} (wave φ) = wave (slope i φ) := by
  rw [wave, lineDerivOp_compCLMOfContinuousLinearEquiv, wave, slope, ← lineDerivOp_fourier_eq]
  rfl

theorem lineDeriv_part (L : ℂ →L[ℝ] ℝ) (i : Fin 3) (φ : 𝓢(Space, ℂ)) :
    ∂_{(Pi.single i 1 : Point 2)} (part L φ) = part L (slope i φ) := by
  ext x
  rw [part_apply, ← lineDeriv_wave, lineDerivOp_apply_eq_fderiv, lineDerivOp_apply_eq_fderiv]
  exact congrArg (fun A : Point 2 →L[ℝ] ℝ => A (Pi.single i 1))
    (L.hasFDerivAt.comp x (wave φ).differentiableAt.hasFDerivAt).fderiv

/-- Multiplication by the squared momentum in radians. -/
def energy (φ : 𝓢(Space, ℂ)) : 𝓢(Space, ℂ) := -∑ i, slope i (slope i φ)

theorem energy_apply (φ : 𝓢(Space, ℂ)) (p : Space) :
    energy φ p = ((2 * Real.pi) ^ 2 * ∑ i, (p i) ^ 2 : ℝ) * φ p := by
  simp only [energy, neg_apply, sum_apply, slope_apply]
  push_cast
  rw [← Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination (-(2 * Real.pi) ^ 2 * p i ^ 2 * φ p : ℂ) * Complex.I_sq

theorem part_neg_sum (L : ℂ →L[ℝ] ℝ) (f : Fin 3 → 𝓢(Space, ℂ)) :
    part L (-∑ i, f i) = -∑ i, part L (f i) := by
  have h : wave (-∑ i, f i) = -∑ i, wave (f i) := by
    simp only [wave, FourierTransform.fourier_neg, FourierTransform.fourier_sum, map_neg, map_sum]
  rw [part, h, map_neg, map_sum]
  rfl

theorem negativeLaplace_part (L : ℂ →L[ℝ] ℝ) (φ : 𝓢(Space, ℂ)) :
    negativeLaplace (part L φ) = part L (energy φ) := by
  simp only [negativeLaplace, lineDeriv_part, energy, part_neg_sum]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Amplitude
end
