module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Step
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Relative
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Root

/-! The one-sided comparison gives the width bound with exponent
three halves at every dyadic radius. Use the same constant for the
ordinary density and the axial value in the marked bridge tests. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Subsequence

open NonGaussian Bridge.Chain
open IntegerCharge.Growth.History (State)
open Scaling.Record.Axis (volumeWeight amplitude_record density_lower)
open Critical (pointDecayConstant)

variable {ν : State} {p A M : ℝ}

theorem adaptive (hν : IsFreeBoundaryState betaChi ν)
    (hp : 3/2 < p) (hA : 0 < A) (hg : ∀ R, Charge.Regular (boxSum ν) p A R)
    (hM : 0 < M) (hw : ∀ i j : ℕ, i ≤ j → volumeWeight ν i ≤ M * volumeWeight ν j) :
    ∃ D : ℝ, ∀ v, Adaptive.Record ν (3/2) D v := by
  obtain ⟨c,hc,hl⟩ := density_lower hν (by linarith only [hp]) hA hg 1
  simp only [one_mul] at hl
  let C := (2:ℝ)^(3/2:ℝ) * Real.sqrt M
  let D := max (max 1 C) (max c⁻¹ pointDecayConstant)
  have h₁ : 1 ≤ D := (le_max_left ..).trans (le_max_left ..)
  have h₂ : C ≤ D := (le_max_right ..).trans (le_max_left ..)
  have h₃ : c⁻¹ ≤ D := (le_max_left ..).trans (le_max_right ..)
  have h₄ : pointDecayConstant ≤ D := (le_max_right ..).trans (le_max_right ..)
  refine ⟨D,fun v => ⟨h₁,fun j t ht => ?_,fun j t ht => ?_,fun j => ?_⟩⟩
  · have hr := amplitude_record hν hM (j := v) (fun i hi => hw i v hi)
    refine (Adaptive.width_ratio hr (by omega : j ≤ v)).trans ?_
    rw [show (2:ℝ)^v/2^j = 2^t by rw [← ht,pow_add]; field_simp]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (by positivity))
      (Qualification.amplitude_pos hν _).le
  · have hd := (le_inv_mul_iff₀ hc).mpr (hl (2^v) (one_le_pow₀ one_le_two))
    have he := hd.trans (mul_le_mul_of_nonneg_right h₃ (Threshold.axial_pos hν _).le)
    refine (Adaptive.density_ratio hν (by omega : j ≤ v)).trans ?_
    rw [show (2:ℝ)^v/2^j = 2^t by rw [← ht,pow_add]; field_simp,mul_comm D,mul_assoc]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  · exact (Adaptive.axial_density hν j).trans (mul_le_mul_of_nonneg_right h₄
      (Threshold.boxDensity_pos hν (by positivity)).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Subsequence
