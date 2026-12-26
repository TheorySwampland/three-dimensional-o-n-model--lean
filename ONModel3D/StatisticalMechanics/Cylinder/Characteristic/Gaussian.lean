module

public import ONModel3D.StatisticalMechanics.Cylinder.Characteristic.Definition
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-! Fourier testing of independent real Gaussian coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Characteristic

open Finset MeasureTheory Filter
open Mehler (Label)
open Reading (Pair Full)
open scoped Topology Matrix InnerProductSpace BoundedContinuousFunction

open FixedCenter.Four

variable {I : Type} [Fintype I] {u v t : ℝ}

def wave (x : ℝ) := Complex.exp ((x : ℂ) * Complex.I)

def decay (x : ℝ) := (Real.exp (-x / 2) : ℂ)

theorem wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  rw [wave, wave, wave, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem wave_sum (f : I → ℝ) : wave (∑ i, f i) = ∏ i, wave (f i) := by
  rw [wave, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  rfl

theorem decay_add (x y : ℝ) : decay (x+y) = decay x * decay y := by
  rw [decay, decay, decay, neg_add, add_div, Real.exp_add, Complex.ofReal_mul]

theorem decay_sum (f : I → ℝ) : decay (∑ i, f i) = ∏ i, decay (f i) := by
  rw [decay, ← Finset.sum_neg_distrib, Finset.sum_div, Real.exp_sum, Complex.ofReal_prod]
  rfl

theorem real_wave (ht : 0 ≤ t) (a : ℝ) :
    (∫ x, wave (a*x) ∂ProbabilityTheory.gaussianReal 0 t.toNNReal) = decay (t*a^2) := by
  simp only [wave, Complex.ofReal_mul]
  rw [← charFun_apply_real, ProbabilityTheory.charFun_gaussianReal, Real.coe_toNNReal t ht,
    decay, Complex.ofReal_exp]
  push_cast
  congr 1
  ring

theorem gaussian (ht : 0 ≤ t) (a : I → ℝ) :
    (∫ x, wave (a ⬝ᵥ x) ∂Noise.gaussian 0 t.toNNReal) = decay (t * (a ⬝ᵥ a)) := by
  simp only [dotProduct, wave_sum, Noise.gaussian, Pi.zero_apply]
  rw [integral_fintype_prod_eq_prod (fun i x => wave (a i * x)), Finset.mul_sum, decay_sum]
  exact prod_congr rfl fun i _ => by rw [real_wave ht, sq]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Characteristic
end
