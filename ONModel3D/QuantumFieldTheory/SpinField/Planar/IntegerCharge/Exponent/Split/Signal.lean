module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split.Shift
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split.Arm
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split.Shell
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Window.Signal
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Position.Visit
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation.Result

/-! A small ratio of charge to magnetic density at the far scale
makes the terminal term in the one-visit triangle negligible.
The shell uses the enlarged radius at index i + 5. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split

open NonGaussian Scaling Scaling.Collision
open Qualification (site)
open Threshold (axial axialRatio visitRatio)
open Threshold.Window (pointFactor pointFactor_pos)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}

theorem signal (h : Magnetic ν S z μ Δ) :
    ∃ ε d : ℝ, 0 < ε ∧ 0 < d ∧ ∀ i j : ℕ, rate ν j ≤ ε * rate ν i →
      ∀ x u w : Site, Band j x u → Shell i u w →
        d * amp ν i ≤ Bridge.background ν (x-u) 0 (w-u) := by
  obtain ⟨P,hP⟩ := Bridge.Arm.exists_visit
  obtain ⟨K,hK,harm⟩ := arm h hP
  obtain ⟨c,C,hc,hC,hpair⟩ := pair h
  obtain ⟨D,hD,hshift⟩ := shift h 5
  have hD' := zero_lt_one.trans_le hD
  have hy (j : ℕ) : axialRatio ν P (2^j) ≤ K/c * rate ν j := by
    change P (site j) / axial ν (2^j) ≤ K/c * (amp ν j / mass ν j)
    rw [div_mul_div_comm]
    exact div_le_div₀ (mul_pos hK (amp_pos h.free j)).le (harm j).2
      (mul_pos hc (mass_pos h.free j)) (hpair j).1
  have hz (i : ℕ) : rate ν i ≤ D*K * visitRatio ν P (2^(i+5)) := by
    refine (hshift i).2.2.2.1.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hD'.le
    change amp ν (i+5) / mass ν (i+5) ≤ K * (P (site (i+5)) / mass ν (i+5))
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (harm (i+5)).1 (mass_pos h.free _).le
  let ε := (c/C / (2*pointFactor)) / (K/c * (D*K))
  have hε : 0 < ε := by
    have := pointFactor_pos
    unfold ε
    positivity
  refine ⟨ε,(D*K)⁻¹/2,hε,by positivity,fun i j hr x u w hx hw => ?_⟩
  have hsmall : axialRatio ν P (2^j) ≤ c/C / (2*pointFactor) * visitRatio ν P (2^(i+5)) := by
    refine (hy j).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (hr.trans (mul_le_mul_of_nonneg_left (hz i) hε.le)) (div_pos hK hc).le).trans_eq ?_
    rw [← mul_assoc ε, ← mul_assoc, mul_left_comm (K/c) ε]
    exact congrArg (· * _) (div_mul_cancel₀ _ (by positivity : K/c * (D*K) ≠ 0))
  have hl : c/C * axial ν (2^j) ≤ twoPoint ν (x-u) := by
    refine (mul_le_mul_of_nonneg_left (hpair j).2.1 (div_pos hc hC).le).trans ?_
    rw [← mul_assoc, div_mul_cancel₀ _ hC.ne']
    exact (hpair j).2.2.1 _ (by linarith only [hx.2, norm_nonneg (x-u)])
  have hxu : ((2^j : ℕ) : ℝ) ≤ ‖x-u‖ := by exact_mod_cast hx.1
  refine le_trans ?_ (Threshold.Window.signal_lower h.free hP (by positivity : 0 < (2:ℕ)^(i+5))
    (div_pos hc hC) hl (hP.le_axis hxu) hw.1 (hP.axis_le (shell_norm hw)) hsmall)
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ((inv_mul_le_iff₀ (mul_pos hD' hK)).mpr ?_) zero_le_two
  rw [mul_assoc]
  exact (hshift i).1.trans (mul_le_mul_of_nonneg_left (harm (i+5)).1 hD'.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split
