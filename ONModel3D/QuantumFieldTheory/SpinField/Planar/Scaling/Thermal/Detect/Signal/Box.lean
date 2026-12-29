module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Signal.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Signal.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The variance of a weighted sum over a box in a row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Signal

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Signal
open Critical NonGaussian MeasureTheory
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s : Finset Site} {w : Site → ℝ}
  {x₀ : Site} {ℓ K A : ℝ} {n : ℕ}

theorem normalizer_pos (hν : Row β ν) (hℓ : 1 ≤ ℓ) :
    0 < Real.sqrt (ℓ ^ 3 * boxSum ν (2 * ⌊ℓ⌋₊)) :=
  Real.sqrt_pos.mpr (mul_pos (pow_pos (zero_lt_one.trans_le hℓ) _) (hν.boxSum_pos _))

theorem variance_le_card (hν : Row β ν)
    (hs : ∀ x ∈ s, ∀ y ∈ s, y - x ∈ box n) (hA : 0 ≤ A)
    (hw : ∀ x ∈ s, |w x| ≤ A) :
    variance ν s w ≤ (s.card : ℝ) * (A^2 * boxSum ν n) := by
  rw [variance, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun x hx => ?_
  have hr : (∑ y ∈ s, twoPoint ν (y - x)) ≤ boxSum ν n :=
    sum_spinTwoPoint_le (hν.input.positive.twoPoint_nonneg) (hs x hx)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr (sq_nonneg _))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_right
    ((mul_le_mul (hw x hx) (hw y hy) (abs_nonneg _) hA).trans_eq (sq A).symm)
    (hν.input.positive.twoPoint_nonneg _)

theorem variance_le_of_box (hν : Row β ν) (hℓ : 1 ≤ ℓ)
    (hK : 0 ≤ K) (hs : ∀ x ∈ s, x - x₀ ∈ box ⌊ℓ⌋₊)
    (hw : ∀ x ∈ s, |w x| ≤ K * (Real.sqrt (ℓ ^ 3 * boxSum ν (2 * ⌊ℓ⌋₊)))⁻¹) :
    variance ν s w ≤ 27 * K ^ 2 := by
  have hp := zero_lt_one.trans_le hℓ
  have hb := hν.boxSum_pos (2 * ⌊ℓ⌋₊)
  refine (variance_le_card hν (translated_sub_mem hs) (by positivity) hw).trans
    ((mul_le_mul_of_nonneg_right (translated_card_le hℓ hs) (by positivity)).trans_eq ?_)
  rw [mul_pow K, inv_pow, Real.sq_sqrt (by positivity)]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Signal
end
