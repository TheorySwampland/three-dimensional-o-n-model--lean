module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Observation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Comparison of the two integer roundings of the microscopic report
mesh with the real-time smoothing radius. Every fixed power of the
report fraction is negligible on the smoothing scale. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete

open Filter Stress.Fixed.Construction
open Speed (spacing error)
open Equator.Peak.Wall (terminal tendsto_terminal)
open scoped Topology

variable {h : ℕ → ℝ} {a δ ε ξ γ α κ : ℝ}

theorem terminal_log :
    ∀ᶠ t in atTop, t / 2 ≤ Real.log (terminal t) ∧ Real.log (terminal t) ≤ t := by
  filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_ge_atTop (2 * Real.log 2)] with t ht ht'
  have he : Real.exp t / 2 < terminal t := Nat.div_two_lt_floor (Real.one_le_exp_iff.mpr ht)
  have hl := Real.log_le_log (by positivity) he.le
  rw [Real.log_div (Real.exp_pos t).ne' (by positivity), Real.log_exp] at hl
  exact ⟨by linarith, (Real.log_le_log (lt_trans (by positivity) he)
    (Nat.floor_le (Real.exp_pos t).le)).trans_eq (Real.log_exp t)⟩

theorem report_power_le (hh : ReportScaleBound h a δ) (hε : 0 < ε) (hξ : ξ < δ) (C : ℝ) :
    ∀ᶠ t in atTop, h (terminal t) ^ ε ≤ error ξ t ^ C := by
  have hp := hh.amplitude
  let d := a * ε * (1 / 2 : ℝ) ^ δ
  have hd : 0 < d := by unfold d; positivity
  filter_upwards [tendsto_terminal.eventually (hh.power_bound hε), terminal_log,
    eventually_gt_atTop (0 : ℝ), (tendsto_rpow_atTop (sub_pos.mpr hξ)).eventually_ge_atTop (C / d)]
    with t ht hl ht₀ ht'
  rw [Real.rpow_sub ht₀, le_div_iff₀ (Real.rpow_pos_of_pos ht₀ _), div_mul_eq_mul_div,
    div_le_iff₀ hd] at ht'
  refine ht.trans ?_
  rw [stretchedError, error, ← Real.exp_mul, Real.exp_le_exp, neg_mul, neg_le_neg_iff]
  calc
    _ = C * t ^ ξ := mul_comm _ _
    _ ≤ t ^ δ * d := ht'
    _ = a * ε * (t / 2) ^ δ := by
      rw [show t / 2 = t * (1 / 2) by ring, Real.mul_rpow ht₀.le (by norm_num)]
      unfold d
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hl.1 hh.exponent.le) (by positivity)

theorem report_negligible (hh : ReportScaleBound h a δ) (hε : 0 < ε)
    (hξ : 0 < ξ) (hδ : ξ < δ) (C : ℝ) :
    Tendsto (fun t => h (terminal t) ^ ε / error ξ t ^ C) atTop (𝓝 0) := by
  have he : Tendsto (error ξ) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_rpow_atTop hξ)
  refine squeeze_zero' ?_ ?_ he
  · filter_upwards [tendsto_terminal.eventually hh.positive] with t ht
    have hp := Speed.error_pos ξ t
    positivity
  filter_upwards [report_power_le hh hε hδ (C + 1)] with t ht
  rw [Real.rpow_add (Speed.error_pos ξ t), Real.rpow_one] at ht
  exact (div_le_iff₀' (Real.rpow_pos_of_pos (Speed.error_pos ξ t) C)).mpr ht

theorem error_power_le (h : ξ < δ) (hε : 0 < ε) (hγ : 0 < γ) :
    ∀ᶠ t in atTop, error δ t ^ ε ≤ error ξ t ^ γ := by
  filter_upwards [Speed.error_rpow_le h (div_pos hε hγ)] with t ht
  have he := Real.rpow_le_rpow (Real.rpow_nonneg (Speed.error_pos δ t).le _) ht hγ.le
  rwa [← Real.rpow_mul (Speed.error_pos δ t).le, div_mul_cancel₀ _ hγ.ne'] at he

theorem report_lower (hα : 0 < α) (hκ : 0 < κ) :
    ∀ᶠ t in atTop, error (1 / 200 * (α / 20) * κ) t ≤ reportScale α κ (terminal t) := by
  filter_upwards [tendsto_terminal.eventually (reportScale_upper hα hκ), terminal_log,
    eventually_ge_atTop (0 : ℝ)] with t ht hl ht₀
  rw [one_div, Real.log_inv] at ht
  rw [error, ← Real.le_log_iff_exp_le (reportScale_pos _ _ _)]
  exact neg_le.mp (ht.trans (Real.rpow_le_rpow ((by positivity : 0 ≤ t / 2).trans hl.1)
    hl.2 (by positivity)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete
