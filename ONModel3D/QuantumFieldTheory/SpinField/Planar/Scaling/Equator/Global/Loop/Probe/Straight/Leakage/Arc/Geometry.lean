module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Definition
public import UniqueCFT.Entropy.Inner.Polygon.Arc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The side and aperture bounds use only the product of the side count and arm length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner
open UniqueCFT.Entropy.Sweep.Inner.Saturation (armSecant)
open UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon
open Window.Pulse
open Front (mask mask_valid)

variable {n : ℕ} {w t x r : ℝ}

private theorem label_margin (hnw : 1000 ≤ (n:ℝ)*w) (hr : 0 < r) (hx : x ∈ labels) :
    8*r ≤ UniqueCFT.Geometry.Polygon.radius n w x r := by
  refine mul_le_mul_of_nonneg_right ?_ hr.le
  have h := mul_le_mul hnw hx.1 (by norm_num : (0:ℝ) ≤ 1/16)
    ((by norm_num : (0:ℝ) ≤ 1000).trans hnw)
  linarith only [h]

theorem label_radius (_hw : 0 < w) (hnw : 1000 ≤ (n:ℝ)*w)
    (hr : 0 < r) (hx : x ∈ labels) : r ≤ UniqueCFT.Geometry.Polygon.radius n w x r := by
  have h := label_margin hnw hr hx
  linarith only [hr,h]

theorem extent_bounds (hn : 2 ≤ n) (hw : 0 < w) (hnw : 1000 ≤ (n:ℝ)*w)
    (hx : x ∈ labels) :
    w*exp t/16 ≤ extent n w t x ∧ extent n w t x ≤ w*exp t := by
  let q := UniqueCFT.Geometry.Polygon.radius n w x (exp t)
  have hr := exp_pos t
  have hp := (turn_half hn).1
  have he : turn n * q = (π*x) * (w*exp t) := by
    have hN : (n:ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < n)).ne'
    unfold turn q UniqueCFT.Geometry.Polygon.radius
    field_simp
  have hR : 8*exp t ≤ q := label_margin hnw hr hx
  have hq : 0 ≤ q := by linarith only [hR,hr]
  have hq' : 0 ≤ q - exp t := by linarith only [hR,hr]
  obtain ⟨ht,ht'⟩ := tan_bounds hn
  have hC : 0 ≤ x := (by norm_num : (0:ℝ) ≤ 1/16).trans hx.1
  change w*exp t/16 ≤ 2*tan (turn n/2)*(q-exp t) ∧ 2*tan (turn n/2)*(q-exp t) ≤ w*exp t
  constructor
  · have h₁ := mul_le_mul (show turn n ≤ 2*tan (turn n/2) by linarith only [ht])
      (show q/2 ≤ q - exp t by linarith only [hR,hr])
      (div_nonneg hq zero_le_two) (by linarith only [ht,hp])
    have h₂ := mul_le_mul_of_nonneg_right
      (mul_le_mul pi_gt_three.le hx.1 (by norm_num : (0:ℝ) ≤ 1/16) pi_pos.le)
      (mul_pos hw hr).le
    linarith only [h₁,h₂,he,mul_pos hw hr]
  · have h₁ := mul_le_mul (mul_le_mul_of_nonneg_left ht' zero_le_two)
      (sub_le_self q hr.le) hq' (mul_nonneg zero_le_two hp.le)
    have h₂ := mul_le_mul_of_nonneg_right
      (mul_le_mul pi_lt_four.le hx.2 hC (by norm_num : (0:ℝ) ≤ 4))
      (mul_pos hw hr).le
    linarith only [h₁,h₂,he,mul_pos hw hr]

theorem cut_half (hn : 2 ≤ n) : UniqueCFT.Geometry.Crown.cut n ≤ π/2 := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  exact (div_le_self (by positivity : 0 ≤ π/4) h).trans (by linarith only [pi_pos])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage
end
