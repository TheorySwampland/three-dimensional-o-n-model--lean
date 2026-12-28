module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Stopping
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Lower

/-! Price of the damage until stopping, including the exceptional
sites discarded at the stopping table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump

open Scaling.Thermal Scaling.Thermal.Length Critical StatisticalMechanics.PhaseDiagram
open Scaling.Thermal.Length.Weak (level level_sq)
open NonGaussian (betaChi)

variable {s t : ℕ} {β n V W : ℝ}

theorem level_ratio (hβ : β ∈ Set.Ioc 0 betaChi) (ht : 1 ≤ t) (hs : t ≤ s) :
    level β s ^ 2 * ((s:ℝ)/t) ≤ slidingConstant * level β t ^ 2 := by
  have hp : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hq : 0 < (s:ℝ) := Nat.cast_pos.mpr (ht.trans hs)
  have hf := free_regular hβ
  have hu := sliding_of_reflection hf.reflection hf.symmetric hf.nonneg ht hs
  rw [level_sq hβ,level_sq hβ]
  refine le_trans (le_of_eq ?_)
    ((mul_le_mul_of_nonneg_right hu (inv_nonneg.mpr hp.le)).trans_eq ?_)
  · change _ = X β s / (s:ℝ)^2 * (t:ℝ)⁻¹
    field_simp
  change slidingConstant * (X β t / (t:ℝ)^2) * (t:ℝ)⁻¹ = _
  field_simp

def budget (β n : ℝ) (s t : ℕ) :=
  74 * slidingConstant * n^2 * level β t^2 / ((s:ℝ)/t)

theorem expense (hβ : β ∈ Set.Ioc 0 betaChi) (ht : 1 ≤ t) (hs : t ≤ s)
    (hn : 0 < n) (hv : V / n^2 ≤ 2 * level β s^2)
    (hw : 2 * W * (s:ℝ)^2 ≤ n * (t:ℝ)^2) :
    V + 2 * W * (72 * slidingConstant * level β t^2 * n) ≤ budget β n s t := by
  have hp : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hq : 0 < (s:ℝ) := Nat.cast_pos.mpr (ht.trans hs)
  have hr : (t:ℝ) ≤ s := Nat.cast_le.mpr hs
  have h₀ : 2 * W * ((s:ℝ)/t) ≤ n := by
    rw [← mul_div_assoc,div_le_iff₀ hp]
    apply le_of_mul_le_mul_right _ hq
    linarith only [hw,mul_le_mul_of_nonneg_left hr (mul_nonneg hn.le hp.le)]
  have h₁ := mul_le_mul_of_nonneg_right
    ((div_le_iff₀ (sq_pos_of_pos hn)).mp hv) (div_pos hq hp).le
  have h₂ := mul_le_mul_of_nonneg_right (level_ratio hβ ht hs)
    (show 0 ≤ 2*n^2 by positivity)
  have hc := slidingConstant_pos
  have h₃ := mul_le_mul_of_nonneg_right h₀
    (show 0 ≤ 72 * slidingConstant * level β t^2 * n by positivity)
  unfold budget
  rw [le_div_iff₀ (div_pos hq hp)]
  linarith only [h₁,h₂,h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump
end
