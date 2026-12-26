module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Magnetic
import Mathlib.Tactic

/-! The magnetization has the same ordinary limit at both endpoints. -/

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
open Real
open PhaseDiagram (torusMean)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation (continuous_total)
open Cylinder.Typical (moment)

theorem Estimate.low_magnetic (he : Estimate N β ρ m r a b) (hs : Span a b)
    (hN : 2 ≤ N.val) (hβ : 0 < β) (hρ : 0 < ρ) (hm : 0 < m) :
    Tendsto (fun L => magnetic N L β ρ m r (a L)) widths
      (𝓝 (spontaneousMagnetization N β)) := by
  have hq := drive_pos hρ hm r
  have h₁ := hs.length hN hβ hρ hm r
  have h₂ := (he.low_limit hs).div_atTop (hs.large.const_mul_atTop (pow_pos hq 2))
  have h₃ := (tendsto_const_nhds (x := d N)).div_atTop (hs.large.const_mul_atTop hq)
  have hu := (((h₁.sub h₂).add (h₃.pow 2)).sqrt).sub h₃
  rw [sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero, sub_zero,
    Real.sqrt_sq (PhaseDiagram.spontaneousMagnetization_mem_Icc N β).1] at hu
  refine hu.congr' ?_
  filter_upwards [hs.positive] with L hL
  rw [← magnetic_square N L β hρ hm r hL.1, Real.sqrt_sq
    (add_nonneg (magnetic_nonneg L β hN hρ hm r hL.1)
      (div_nonneg (d_nonneg N) (mul_nonneg hq.le (mul_nonneg (width_pos L).le hL.1.le)))),
    add_sub_cancel_right]

theorem Estimate.high_magnetic (he : Estimate N β ρ m r a b) (hs : Span a b)
    (hN : 2 ≤ N.val) (hβ : 0 < β) (hρ : 0 < ρ) (hm : 0 < m) :
    Tendsto (fun L => magnetic N L β ρ m r (b L)) widths
      (𝓝 (spontaneousMagnetization N β)) := by
  have hq := drive_pos hρ hm r
  have h₁ := he.low_magnetic hs hN hβ hρ hm
  have h₂ := (he.drop hs).div_atTop (hs.large.const_mul_atTop hq)
  have h := h₁.sub h₂
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [hs.positive] with L hL
  have := width_pos L
  have := hL.1
  rw [velocity_eq, velocity_eq]
  field_simp
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
