module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Cancellation of the two magnetic units and of the two powers
of the box susceptibility. The remaining fourth power depends
only on the prescribed report weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Forecast

open MeasureTheory
open NonGaussian (betaChi boxSum)
open NonGaussian.Threshold (boxSum_pos axial axial_pos axial_upper)
open Critical (pointDecayConstant pointDecayConstant_pos)
open Equator.Window.Prediction (magnetic magnetic_pos magnetic_sq)

def factor (ν : ProbabilityMeasure (SpinConfiguration 2)) (K M β : ℝ) (s : ℕ) :=
  let a := K * Real.sqrt (1+|4*M|) * magnetic ν s
  let b := K * (1+|4*M|) * magnetic ν s * magnetic ν s
  4*a*a*b^(1-β)

def scaleConstant (K : ℝ) := 400*K^3*(1+pointDecayConstant)^2

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {K M β : ℝ} {s : ℕ}

theorem factor_nonneg (hν : IsFreeBoundaryState betaChi ν) (hK : 1 ≤ K)
    (M β : ℝ) (s : ℕ) : 0 ≤ factor ν K M β s := by
  have h₀ := zero_lt_one.trans_le hK
  have h₁ := magnetic_pos hν s
  unfold factor
  dsimp only
  positivity

theorem cancel (hν : IsFreeBoundaryState betaChi ν) (hK : 1 ≤ K) (hM : 1 ≤ M)
    (hβ : β ∈ Set.Ioo (0:ℝ) 1) (hs : 1 ≤ s) :
    4*(M / boxSum ν s)^2 * factor ν K M β s * (s:ℝ)^6 * axial ν s ^ β ≤
      scaleConstant K * M^4 := by
  let X := boxSum ν s
  let B := X / (s:ℝ)^3
  let D := 5*K*M*(1+pointDecayConstant)*B
  let a := K * Real.sqrt (1+|4*M|) * magnetic ν s
  let b := K * (1+|4*M|) * magnetic ν s * magnetic ν s
  have hc := pointDecayConstant_pos
  have hm := zero_lt_one.trans_le hM
  have hk := zero_lt_one.trans_le hK
  have hx : 0 < X := boxSum_pos hν s
  have hu := magnetic_pos hν s
  have ht : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have hB : 0 < B := by unfold B; positivity
  have hD : 0 < D := by unfold D; positivity
  have hb : 0 < b := by unfold b; positivity
  have hY : magnetic ν s ^ 2 ≤ B := by
    rw [magnetic_sq hν]
    exact div_le_div_of_nonneg_left hx.le (by positivity)
      (pow_le_pow_left₀ ht.le (le_add_of_nonneg_right zero_le_one) _)
  have h₁ : b ≤ D := by
    rw [show b = K*(1+|4*M|)*magnetic ν s^2 by unfold b; ring]
    have hT : 1 + |4*M| ≤ 5*M := by
      rw [abs_of_nonneg (by positivity : 0 ≤ 4*M)]
      linarith only [hM]
    exact mul_le_mul ((mul_le_mul_of_nonneg_left hT hk.le).trans
      ((show K*(5*M) = 5*K*M by ring).le.trans
        (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hc.le))))
      hY (sq_nonneg _) (by positivity)
  have h₂ : axial ν s ≤ D := by
    have h := axial_upper hν hs
    rw [mul_div_assoc] at h
    have hk' : 1 ≤ 5*K*M :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hK) hM
    exact h.trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left zero_le_one).trans
        (le_mul_of_one_le_left (by positivity) hk')) hB.le)
  have h₃ : a^2 ≤ K*D := by
    have he : a^2 = K*b := by
      unfold a b
      rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
      ring
    exact he.le.trans (mul_le_mul_of_nonneg_left h₁ hk.le)
  have h₄ : b^(1-β) * axial ν s ^ β ≤ D := by
    refine (mul_le_mul (Real.rpow_le_rpow hb.le h₁ (sub_nonneg.mpr hβ.2.le))
      (Real.rpow_le_rpow (axial_pos hν s).le h₂ hβ.1.le) (Real.rpow_nonneg (axial_pos hν s).le _)
      (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hD,sub_add_cancel,Real.rpow_one]
  calc
    _ = (16*(M/X)^2*(s:ℝ)^6) * (a^2 * (b^(1-β) * axial ν s ^ β)) := by
      change 4*(M/X)^2 * (4*a*a*b^(1-β)) * (s:ℝ)^6 * axial ν s ^ β = _
      ring
    _ ≤ (16*(M/X)^2*(s:ℝ)^6) * ((K*D) * D) :=
      mul_le_mul_of_nonneg_left (mul_le_mul h₃ h₄
        (mul_nonneg (Real.rpow_nonneg hb.le _) (Real.rpow_nonneg (axial_pos hν s).le _))
        (by positivity)) (by positivity)
    _ = _ := by
      unfold D B scaleConstant
      field_simp
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Forecast
end
