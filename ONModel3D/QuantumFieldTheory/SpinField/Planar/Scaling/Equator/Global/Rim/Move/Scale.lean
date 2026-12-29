module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Move.Side
import Mathlib.Tactic.Linarith

/-! Common size bounds for the three successive changes in the frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Move

open MeasureTheory Set Filter
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump
open Arm.Slot (charge charge_eq)

structure Scale (r d w q t H : ℝ) : Prop where
  radius : 0 < r
  margin : d ∈ Ioc (0:ℝ) (1/2)
  width : w ≤ (1-2*d)*r
  height : 0 < q
  shift : 16*q/d ≤ d/256
  tilt : |t| ≤ d/256
  depth : H ∈ Icc (r/2) (3*r/4)

variable {r d w q t H x : ℝ}

namespace Scale

theorem gap (p : Scale r d w q t H) : 0 < d*r := mul_pos p.margin.1 p.radius

theorem half (p : Scale r d w q t H) : d*r ≤ r/2 := by
  linarith only [mul_le_mul_of_nonneg_right p.margin.2 p.radius.le]

theorem thin (p : Scale r d w q t H) : q*r ≤ d*r/8192 := by
  have hd := p.margin.1
  have hx := (div_le_iff₀ hd).mp p.shift
  have hy := mul_le_mul_of_nonneg_left p.margin.2 hd.le
  have hu : q ≤ d/8192 := by linarith only [hx,hy]
  linarith only [mul_le_mul_of_nonneg_right hu p.radius.le]

theorem slope (p : Scale r d w q t H) : |t| ≤ 1/256 := by
  linarith only [p.tilt,p.margin.2]

theorem drift (p : Scale r d w q t H) (hx : |x| ≤ 4*r) : |t*x| ≤ d*r/64 := by
  rw [abs_mul]
  have hd := p.margin.1
  exact (mul_le_mul p.tilt hx (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem half_span (p : Scale r d w q t H) : (1-d)*r ∈ Icc (r/2) r := by
  constructor <;> linarith only [p.half,p.gap]

theorem depth_shift (p : Scale r d w q t H) :
    H - t*((1-d)*r) ∈ Icc (r/3) r ∧ H + t*((1-d)*r) ∈ Icc (r/3) r := by
  have hm := p.half_span
  have hn : |(1-d)*r| ≤ 4*r := abs_le.mpr
    ⟨by linarith only [hm.1,p.radius],by linarith only [hm.2,p.radius]⟩
  obtain ⟨hl,hu⟩ := abs_le.mp (p.drift hn)
  constructor <;> constructor <;> linarith only [hl,hu,p.half,p.depth.1,p.depth.2,p.radius]

theorem extended (p : Scale r d w q t H) (hx : |x| < 4*r) : -H < t*x := by
  linarith only [(abs_le.mp (p.drift hx.le)).1,p.half,p.depth.1,p.radius]

end Scale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Move
end
