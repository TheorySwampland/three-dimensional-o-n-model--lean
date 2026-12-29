module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Pair
import Mathlib.Tactic.Linarith

/-! Even after division by two powers of the actual report width,
one lattice spacing is negligible at every prescribed error power. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation

open Filter Stress.Fixed.Construction
open Equator.Peak.Wall (terminal tendsto_terminal)
open Mesh (Parameters)
open Speed (error)

variable {α κ ξ : ℝ}

theorem spacing_rpow (hp : Parameters α κ) {q : ℝ} (hq : 0 ≤ q) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)⁻¹ * reportScale α κ n ^ (-q) ≤ reportScale α κ n := by
  let δ := 1/200 * (α/20) * κ
  have hd : δ < 1 := by
    unfold δ
    linarith only [hp.alpha_le, mul_le_mul_of_nonneg_left hp.kappa_lt.le hp.alpha.le]
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hm := (tendsto_rpow_atTop (sub_pos.mpr hd)).comp ht
  filter_upwards [reportScale_upper hp.alpha hp.kappa, ht.eventually_gt_atTop 0,
    hm.eventually_ge_atTop (q+1), eventually_gt_atTop 0] with n hn hp' hm' hn'
  change 0 < Real.log (n:ℝ) at hp'
  have he := mul_le_mul_of_nonneg_right hm' (Real.rpow_nonneg hp'.le δ)
  change (q+1) * Real.log (n:ℝ) ^ δ ≤ Real.log (n:ℝ) ^ (1-δ) * Real.log (n:ℝ) ^ δ at he
  rw [← Real.rpow_add hp', sub_add_cancel, Real.rpow_one] at he
  rw [one_div,Real.log_inv] at hn
  have hh := reportScale_pos α κ n
  rw [← Real.log_le_log_iff (by positivity) hh, Real.log_mul (by positivity) (by positivity),
    Real.log_inv, Real.log_rpow hh]
  linarith only [(mul_le_mul_of_nonneg_left hn (show 0 ≤ q+1 by positivity)).trans he]

theorem eventually_report (hp : Parameters α κ)
    (hξ : 0 < ξ) (hδ : ξ < 1/200 * (α/20) * κ) (p : ℝ) :
    ∀ᶠ t in atTop,
      let h := reportScale α κ (terminal t)
      (terminal t:ℝ)⁻¹ * h ^ (-2:ℝ) ≤ error ξ t ^ p ∧ h ≤ error ξ t ^ p := by
  have he := report_negligible (reportScale_bound hp.alpha hp.kappa) zero_lt_one hξ hδ p
  filter_upwards [he.eventually_le_const zero_lt_one,
    tendsto_terminal.eventually (spacing_rpow hp (by norm_num : (0:ℝ) ≤ 2))] with t ht hn
  rw [div_le_iff₀ (Real.rpow_pos_of_pos (Speed.error_pos ξ t) _), one_mul, Real.rpow_one] at ht
  exact ⟨hn.trans ht,ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation
