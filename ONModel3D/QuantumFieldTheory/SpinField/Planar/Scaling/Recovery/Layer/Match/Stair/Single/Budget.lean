module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Single.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rescale the calibrated reader. The common microscopic tolerance
depends on the size of the finite tuple and the amplitude interval. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Stair.Single

open MeasureTheory StatisticalMechanics Critical Filter
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale
local notation "Ω" => SpinConfiguration 2

variable {ν : State} {lo hi ξ : ℝ}

theorem budget (hlo : 0 < lo) (hi : ℝ) (hξ : 0 < ξ) :
    ∃ η : ℝ, 0 < η ∧ ∀ {c s : ℝ} {F G H : Ω → ℝ},
      c ∈ Set.Icc lo hi → s ∈ Set.Icc (1/2:ℝ) 2 →
      Continuous F → Continuous G → Continuous H →
      (∫ σ, (F σ - c * G σ)^2 ∂ν.toMeasure) ≤ η →
      (∫ σ, (G σ - s * H σ)^2 ∂ν.toMeasure) ≤ η →
      (∫ σ, ((c*s)⁻¹ * F σ - H σ)^2 ∂ν.toMeasure) ≤ ξ := by
  let η := (lo/2)^2 * ξ / (2+2*hi^2)
  have hη : 0 < η := by unfold η; positivity
  refine ⟨η,hη,?_⟩
  intro c s F G H hc hs hf hg hh h₁ h₂
  have hcs : lo/2 ≤ c*s := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul hc.1 hs.1 (by norm_num) (hlo.le.trans hc.1)
  have hp := (half_pos hlo).trans_le hcs
  have hi₁ : Integrable (fun σ => 2 * (F σ - c * G σ)^2) ν.toMeasure :=
    (((hf.sub (hg.const_mul c)).pow 2).const_mul _).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hi₂ : Integrable (fun σ => 2*c^2 * (G σ - s * H σ)^2) ν.toMeasure :=
    (((hg.sub (hh.const_mul s)).pow 2).const_mul _).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  refine (mul_le_mul_iff_right₀ (show 0 < (c*s)^2 by positivity)).mp ?_
  rw [← integral_const_mul]
  refine (integral_mono_of_nonneg (.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (hi₁.add hi₂) (.of_forall fun σ => ?_)).trans ?_
  · rw [← mul_pow,mul_sub,mul_inv_cancel_left₀ hp.ne',Pi.add_apply]
    linarith only [sq_nonneg ((F σ - c * G σ) - c * (G σ - s * H σ))]
  rw [integral_add' hi₁ hi₂,integral_const_mul,integral_const_mul]
  have hb := pow_le_pow_left₀ (hlo.le.trans hc.1) hc.2 2
  calc
    _ ≤ 2*η + (2*hi^2)*η := add_le_add
      (mul_le_mul_of_nonneg_left h₁ zero_le_two)
      (mul_le_mul_of_nonneg_left h₂ (by positivity) |>.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb zero_le_two) hη.le))
    _ = (lo/2)^2 * ξ := by
      rw [← add_mul]
      exact mul_div_cancel₀ _ (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (half_pos hlo).le hcs 2) hξ.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Stair.Single
