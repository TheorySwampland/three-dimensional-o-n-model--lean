module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Standard
import Mathlib.Tactic

/-! At the upper endpoint the scaled susceptibility vanishes uniformly over a fixed multiplicative interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
  (fieldLaw fieldFactor total)
open FixedCenter.Large (prismMap)

variable {N L : ℕ+} {β ρ m : ℝ} {r : ℕ} [NeZero r]
variable {a b : ℕ+ → ℝ}
open Excess (upper lower)
variable {δ : ℝ}

omit [NeZero r] in
theorem curvature_limit (hr : 0 < r) : Tendsto (curvature r) atTop (𝓝 0) := by
  have h := ((tendsto_const_nhds (x := (1:ℝ))).div_atTop
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0))).add (regularPart_limit hr)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact (curvature_eq hr ht).symm

theorem Estimate.flat (he : Estimate N β ρ m r a b) (hs : Span a b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in widths, ∀ t ∈ Set.Icc (b L/4) (2 * b L), ‖longitudinal N L β ρ m r t‖ ≤ ε := by
  have hc := ((curvature_limit (NeZero.pos r)).const_mul (d N)).abs
  rw [mul_zero, abs_zero] at hc
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hc.eventually_le_const (half_pos hε))
  have hb := hs.far.atTop_div_const (show (0:ℝ) < 4 by norm_num)
  filter_upwards [hs.positive,hb.eventually_ge_atTop T,hb.eventually_ge_atTop 1,
    he _ (half_pos hε)] with L hL h₀ h₁ h₂ t ht
  have hh := h₂ t ⟨hL.2.1.le.trans (h₁.trans ht.1),ht.2⟩
  have h₃ := (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hL.2.2.le)).trans hh
  have h₄ := hT t (h₀.trans ht.1)
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h₃).1,(abs_le.mp h₄).1],
    by linarith only [(abs_le.mp h₃).2,(abs_le.mp h₄).2]⟩

theorem Estimate.move (he : Estimate N β ρ m r a b) (hs : Span a b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in widths, ∀ t ∈ Set.Icc (b L/4) (2 * b L),
      |velocity N L β ρ m r t - velocity N L β ρ m r (b L)| ≤ ε * b L := by
  filter_upwards [he.flat hs hε, hs.positive] with L h hL t ht
  have hp := hL.2.2
  have hi : b L ∈ Set.Icc (b L/4) (2*b L) := ⟨by linarith, by linarith⟩
  have hw := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (velocity_deriv N L β ρ m r x).hasDerivWithinAt) h (convex_Icc _ _) hi ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hw
  exact hw.trans (mul_le_mul_of_nonneg_left
    (abs_le.mpr ⟨by linarith only [ht.1,hp],by linarith only [ht.2]⟩) hε.le)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
