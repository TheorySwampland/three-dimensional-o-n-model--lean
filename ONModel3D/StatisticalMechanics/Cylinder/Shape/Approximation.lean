module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Outside
import Mathlib.Tactic

/-! Replacing all finite-volume spectral pairings by the continuum sum uniformly over the scaled field window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory Filter
open scoped Topology ComplexConjugate

variable {N L : ℕ+} {β ρ m δ t : ℝ} {r : ℕ} {k : Frequency}
open Excess (lower upper)
open Real

theorem eighth_limit (hd : δ < 1/32) :
    Tendsto (fun L => upper δ L ^ 4 / (L.val:ℝ)^(1/8:ℝ)) widths (𝓝 0) := by
  have h : 0 < 1/8 - δ * 4 := by linarith
  refine (((tendsto_rpow_atTop h).comp Skew.width_limit).inv_tendsto_atTop).congr fun L => ?_
  have hp := width_pos L
  change ((L.val:ℝ) ^ (1/8 - δ * 4))⁻¹ = _
  rw [upper, Real.rpow_sub hp, inv_div, ← Real.rpow_mul_natCast hp.le]
  norm_num

variable [NeZero r]

theorem Peaks.approx (h : Peaks N β ρ m r δ) (hδ : 0 < δ) (hd : δ < 1/32)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L in widths, ∀ t ∈ Set.Icc (lower δ L) (2 * upper δ L),
      upper δ L ^ 2 * |pairing N L β ρ m r t - d N * curvature r t| ≤ ε := by
  obtain ⟨C,hC,h⟩ := h
  let K := (N.val:ℝ) / 2 * (C + 2 * (r:ℝ)^2)^2 * ∑' k, majorant k
  have hx := (eighth_limit hd).const_mul K
  rw [mul_zero] at hx
  filter_upwards [hx.eventually_le_const he, h, (Excess.upper_far hδ).eventually_ge_atTop 1]
    with L hu hf hb t ht
  have ht' := (Excess.lower_pos δ L).trans_le ht.1
  have hbt : 1 ≤ upper δ L * t := by
    rw [Excess.lower_eq] at ht
    rw [mul_comm]
    exact (inv_le_iff_one_le_mul₀ (Excess.upper_pos δ L)).mp ht.1
  have hh := comparison_sum L r ht' (scaledSpectrum N L β ρ m r t)
    (fun i k => comparison_point hC.le hb (NeZero.pos r) ht' hbt i _ (hf t ht i k))
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg (upper δ L))).trans
    (le_trans (le_of_eq ?_) hu)
  unfold K
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
