module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Score.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Local.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Pay for half the exponential decay before applying the reverse
comparison. The remaining decay beats all powers of the spacing. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Score

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh Response
open Selection.Observation.Estimate.Discrete.Common
open Selection.Observation.Estimate.Discrete.Change
open Equator.Trace.Source.Local.Report.External
open Filter
open Real (exp)
open scoped Topology

variable {α κ A β c C ρ d : ℝ}

private theorem tails (hp : Parameters α κ) (hA : 1 < A) (hd : 0 < d) (D E : ℝ) :
    ∀ᶠ n in atTop,
      let h := reportScale α κ n
      (D * h⁻¹^7 + E * h⁻¹^30) * exp (-(d * depth A h)) ≤
        h * exp (-(d/2 * depth A h)) := by
  have hh := reportScale_bound hp.alpha hp.kappa
  have ht (p : ℕ) := Response.Local.tendsto_tail hh hA (half_pos hd) (p:ℝ)
  have hlim := ((ht 8).const_mul D).add ((ht 31).const_mul E)
  filter_upwards [hlim.eventually_le_const (by simp : D*0+E*0 < 1)] with n hn
  let h := reportScale α κ n
  let M := depth A h
  have hh' : 0 < h := reportScale_pos ..
  have h' : D * (h⁻¹^8 * exp (-(d/2 * M))) + E * (h⁻¹^31 * exp (-(d/2 * M))) ≤ 1 := by
    simp only [Real.rpow_neg (reportScale_pos α κ n).le,Real.rpow_natCast,← inv_pow] at hn
    exact hn
  dsimp only
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left
    (by positivity : 0 ≤ h * exp (-(d/2 * M))) h')
  change (D * h⁻¹^7 + E * h⁻¹^30) * exp (-(d*M)) = _
  rw [show -(d*M) = -(d/2*M) + -(d/2*M) by ring,Real.exp_add]
  field_simp
  ring

theorem price_le (hp : Parameters α κ) (hA : 1 < A) (hβ : 0 < β)
    (W : Grid.Window) (k : ℕ) (K : ℝ) :
    ∀ᶠ n in atTop,
      let h := reportScale α κ n
      price W k 3 h K β (depth A h) ≤ h * exp (-(Rigid.decay β/2 * depth A h)) := by
  let B := Grid.Net.capacity k * (3+4:ℝ)^3 + 2*(0:ℕ)
  let D := 216 * K * B^2 * (1 + 4*budget W k)
  let E := 2 * (2 * Rigid.constant (rate W k) (budget W k) 0 * K * Price.span 3 ^ 6 * B ^ 9)
  filter_upwards [tails hp hA (Rigid.decay_pos hβ) D E] with n hn
  refine le_trans (le_of_eq ?_) hn
  unfold price wallCost Shell.total Shell.price E D B
  ring

theorem change_tail (hp : Parameters α κ) (hA : 1 < A*ρ) (hd : 0 < d)
    (hc : 0 < c) (hC : 0 < C) {D : ℝ} (hD : 0 < D) :
    ∀ᶠ n in atTop,
      let h := reportScale α κ n
      let M := depth A h
      1 ≤ M → 2 * (h*M) ≤ 1/4 →
        D * h⁻¹^3 * M^24 * Real.sqrt (C * exp (-(c * (d*M)^ρ))) ≤ h := by
  have hh := reportScale_bound hp.alpha hp.kappa
  have ht := cutoff_decay hh (show 0 < c * d^ρ by positivity) hA ((58:ℕ):ℝ)
  filter_upwards [ht,(hh.tendsto_zero.const_mul (D * Real.sqrt C)).eventually_le_const
    (by simp : D * Real.sqrt C * 0 < 1)] with n he hn h M hM hs
  have hh' : 0 < h := reportScale_pos ..
  have hm : M ≤ h⁻¹ := by rw [inv_eq_one_div,le_div_iff₀ hh']; linarith only [hs]
  have hu : Real.sqrt (C * exp (-(c * (d*M)^ρ))) ≤ Real.sqrt C * h^29 := by
    rw [Real.mul_rpow hd.le (by linarith : 0 ≤ M),← mul_assoc,Real.sqrt_mul hC.le]
    rw [Real.rpow_natCast] at he
    refine mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt he).trans_eq ?_) (Real.sqrt_nonneg _)
    change Real.sqrt (h^58) = h^29
    rw [show 58 = 29*2 by decide,pow_mul,Real.sqrt_sq (by positivity)]
  calc
    _ ≤ D * h⁻¹^3 * h⁻¹^24 * (Real.sqrt C * h^29) := by gcongr
    _ = (D * Real.sqrt C * h) * h := by field_simp
    _ ≤ h := mul_le_of_le_one_left hh'.le hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Score
