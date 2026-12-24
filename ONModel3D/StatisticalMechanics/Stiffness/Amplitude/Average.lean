module

public import ONModel3D.StatisticalMechanics.Stiffness.Amplitude.Parseval
public import ONModel3D.StatisticalMechanics.Stiffness.Amplitude.Sample

/-! Two sampled waves, one of them multiplied by the squared momentum, turn the
lattice sum of a kernel into a local average of its symbol times the squared
momentum. The weight is the rescaled squared profile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Amplitude

open MeasureTheory SchwartzMap QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase
open scoped ComplexConjugate

/-- The weight `R³ |φ(R t)|²` tested against `G` at the momentum `2π t`. -/
def average (R : Scale) (φ : 𝓢(Space, ℂ)) (G : Momentum → ℂ) : ℂ :=
  (R.val ^ 3 : ℝ) * ∫ t in cell, (‖dilate R φ t‖ ^ 2 : ℝ) * G ((2 * Real.pi) • t)

theorem dilate_energy (R : Scale) (φ : 𝓢(Space, ℂ)) (t : Momentum) :
    dilate R (energy φ) t =
      (R.val ^ 2 * momentumSq ((2 * Real.pi) • t) : ℝ) * dilate R φ t := by
  rw [dilate, energy_apply]
  refine congrArg (fun a : ℝ => (a : ℂ) * dilate R φ t) ?_
  simp only [momentumSq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem Fits.energy {R : Scale} {φ : 𝓢(Space, ℂ)} (h : Fits R φ) : Fits R (energy φ) := by
  intro t ht
  rw [dilate_energy, h t ht, mul_zero]

variable {K : Site → ℝ} {F : Momentum → ℂ}

theorem hasSum_average (h : HasSymbol K 0 F) {R : Scale} {φ : 𝓢(Space, ℂ)} (hR : Fits R φ) :
    HasSum (fun q : Site × Site => conj (wave φ (samplePoint R q.1)) *
      wave (energy φ) (samplePoint R q.2) * (K (q.2 - q.1) : ℂ))
      ((R.val ^ 5 : ℝ) * average R φ fun k => momentumSq k * F k) := by
  have hs := hasSum_kernel h (summable_wave R φ) (summable_wave R (energy φ))
    (fun t ht => hasSum_wave hR ht) fun t ht => hasSum_wave hR.energy ht
  convert hs using 1
  rw [average, ← mul_assoc, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  have hn : conj (dilate R φ t) * dilate R φ t = ((‖dilate R φ t‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [map_mul, Complex.conj_ofReal, dilate_energy, ← hn]
  push_cast
  ring

/-- The averages depend on the kernel and not on the choice of its symbol. -/
theorem average_unique {F' : Momentum → ℂ} (h : HasSymbol K 0 F) (h' : HasSymbol K 0 F')
    {R : Scale} {φ : 𝓢(Space, ℂ)} (hR : Fits R φ) :
    average R φ (fun k => momentumSq k * F k) = average R φ fun k => momentumSq k * F' k := by
  have hp : ((R.val ^ 5 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 5 R.property.ne')
  exact mul_left_cancel₀ hp ((hasSum_average h hR).unique (hasSum_average h' hR))

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Amplitude
end
