module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Packing.Factorial
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.Positivity

/-! With uniform sampling the ordered integral is the normalized
finite sum, including configurations with repeated labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Packing

open Finset MeasureTheory Function
open scoped ENNReal

variable {X : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

def uniform (X : Type) [Fintype X] [MeasurableSpace X] : Measure X :=
  ENNReal.ofReal (Fintype.card X : ℝ)⁻¹ • Measure.count

theorem uniform_finset (s : Finset X) :
    uniform X s = ENNReal.ofReal ((s.card:ℝ) / Fintype.card X) := by
  rw [uniform,_root_.smul_apply,smul_eq_mul,Measure.count_apply_finset,
    div_eq_inv_mul,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]

theorem uniform_singleton (x : X) : uniform X {x} = ENNReal.ofReal (Fintype.card X : ℝ)⁻¹ := by
  rw [uniform,_root_.smul_apply,smul_eq_mul,Measure.count_singleton,mul_one]

variable [Nonempty X]

instance : IsProbabilityMeasure (uniform X) where
  measure_univ := by
    rw [← coe_univ,uniform_finset,card_univ,div_self (by positivity),ENNReal.ofReal_one]

variable {I : Type} [Fintype I]

theorem uniform_sum [DecidableEq I] {f : (I → X) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂Measure.pi (fun _ => uniform X)) =
      ENNReal.ofReal (∑ x, ((Fintype.card X : ℝ)⁻¹)^Fintype.card I * f x) := by
  rw [lintegral_fintype,ENNReal.ofReal_sum_of_nonneg
    (fun x _ => mul_nonneg (by positivity) (hf x))]
  refine sum_congr rfl fun x _ => ?_
  rw [Measure.pi_singleton,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),
    mul_comm]
  simp only [uniform_singleton,prod_const,card_univ]

theorem ordered [LinearOrder I] {δ : X → X → ℝ} {K α : ℝ} {d : (I → X) → I → ℝ}
    (h : Cubic (uniform X) δ K) (hK : 0 ≤ K) (hα : 0 ≤ α) (hu : 2*α < 3)
    (hd : Linked δ d) :
    (∑ x : I → X, ((Fintype.card X : ℝ)⁻¹)^Fintype.card I *
      ∏ i, d x i ^ (-α)) ≤ rate K α ^ Fintype.card I * ((Fintype.card I).factorial:ℝ)^(α/3) := by
  have ht := h.factorial (measurable_of_finite _) hK hα hu hd
  have hD (x : I → X) : 0 ≤ ∏ i, d x i ^ (-α) :=
    prod_nonneg fun i _ => Real.rpow_nonneg (hd x i).1 _
  have hp := rate_pos hK hu
  rw [uniform_sum hD] at ht
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Packing
end
