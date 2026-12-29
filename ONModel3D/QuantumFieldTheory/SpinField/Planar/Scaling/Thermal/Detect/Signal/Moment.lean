module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Input
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Four.Free
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Signal.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Signal.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Prediction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Box.Charge
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Critical.AxisWick
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Even moments of a weighted sum are bounded by powers of its variance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Signal

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Signal
open Critical NonGaussian MeasureTheory StatisticalMechanics

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s Λ : Finset Site} {w : Site → ℝ}

theorem variance_nonneg (hν : Row β ν) (s : Finset Site) (w : Site → ℝ) :
    0 ≤ variance ν s w :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      ((hν.input).positive.twoPoint_nonneg _)

theorem integral_pow_le (hν : Row β ν) (s : Finset Site) (w : Site → ℝ)
    (i : Fin 2) (m : ℕ) :
    (∫ σ, (field s w i σ) ^ m ∂ν.toMeasure) ≤
      ∫ σ, (field s (fun x => |w x|) 0 σ) ^ m ∂ν.toMeasure := by
  have h := hν.input
  simp only [field_eq_weightedSpin]
  exact (h.positive.power_le_abs i s w m).trans_eq
    (h.symmetric.swap_integral s _ i 0 (g := fun x => x ^ m) (by fun_prop))

theorem integral_pow_volume_le (hν : Row β ν) (hs : s ⊆ Λ)
    (w : Site → ℝ) (i : Fin 2) (m : ℕ) :
    |∫ σ, (field s w i σ) ^ m ∂(volumeLaw β Λ 0 (exterior 0)).toMeasure| ≤
      ∫ σ, (field s (fun x => |w x|) 0 σ) ^ m ∂ν.toMeasure := by
  have he (μ : ProbabilityMeasure (SpinConfiguration 2)) (v : Site → ℝ) (j : Fin 2) :=
    integral_product_weightedSpin μ s (fun _ : Fin m => j) (fun _ => v)
  simp only [Fin.prod_const] at he
  simp only [field_eq_weightedSpin]
  rw [he, he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  rw [abs_mul, Finset.abs_prod]
  exact mul_le_mul_of_nonneg_left
    (Detect.ContactGrid.spinMoment_volume_le hν (x := fun j => (z j).val)
      (Λ := Λ) (fun j => hs (z j).property) (fun _ => i))
    (Finset.prod_nonneg fun _ _ => abs_nonneg _)

private theorem opposite (hν : Row β ν) : OppositeAxes ν 0 1 := by
  rw [hν.state]
  exact NonGaussian.Bridge.freeState_opposite hν.pos.le

theorem integral_even_abs_le (hν : Row β ν)
    (s : Finset Site) (w : Site → ℝ) (m : ℕ) :
    (∫ σ, (field s (fun x => |w x|) 0 σ) ^ (2*m) ∂ν.toMeasure) ≤
      ((2*m).factorial : ℝ) / (2^m * m.factorial) * (variance ν s w / 2)^m := by
  have h := hν.input
  have hw := (opposite hν).wick h.symmetric (by decide) s
    (fun x => |w x|) (fun _ _ => abs_nonneg _) m
  rw [h.symmetric.integral_weightedSpin_sq h.reflected.stationary] at hw
  simp only [field_eq_weightedSpin, variance_eq_spinForm]
  norm_num at hw
  exact hw

private theorem coefficient_le (m : ℕ) {V : ℝ} (hV : 0 ≤ V) :
    ((2*m).factorial : ℝ) / (2^m * m.factorial) * (V / 2)^m ≤ m.factorial * V^m := by
  have h : ((2*m).factorial : ℝ) ≤ (4 : ℝ)^m * m.factorial * m.factorial := by
    have hb : (2*m).factorial ≤ 4^m * m.factorial * m.factorial := by
      have he : (2*m).choose m * m.factorial * m.factorial = (2*m).factorial := by
        rw [two_mul]
        exact Nat.add_choose_mul_factorial_mul_factorial m m
      rw [← he]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.centralBinom_le_four_pow m))
    exact_mod_cast hb
  refine (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right h (by positivity : 0 ≤ (2 : ℝ)^m * m.factorial))
      (by positivity : 0 ≤ (V / 2)^m)).trans_eq ?_
  rw [div_pow, show (4 : ℝ)^m = 2^m * 2^m by rw [← mul_pow]; norm_num]
  field_simp

theorem integral_even_le (hν : Row β ν) (s : Finset Site) (w : Site → ℝ)
    (i : Fin 2) (m : ℕ) :
    (∫ σ, (field s w i σ) ^ (2*m) ∂ν.toMeasure) ≤ m.factorial * variance ν s w ^ m :=
  (integral_pow_le hν s w i _).trans
    ((integral_even_abs_le hν s w m).trans (coefficient_le m (variance_nonneg hν s w)))

theorem integral_even_volume_le (hν : Row β ν) (hs : s ⊆ Λ)
    (w : Site → ℝ) (i : Fin 2) (m : ℕ) :
    (∫ σ, (field s w i σ) ^ (2*m) ∂(volumeLaw β Λ 0 (exterior 0)).toMeasure) ≤
      m.factorial * variance ν s w ^ m :=
  (le_abs_self _).trans ((integral_pow_volume_le hν hs w i _).trans
    ((integral_even_abs_le hν s w m).trans (coefficient_le m (variance_nonneg hν s w))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Signal
end
