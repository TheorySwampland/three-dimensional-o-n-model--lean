module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Port.Crossing
import Mathlib.Tactic.Linarith

/-! Away from the meridian strip the cap height varies monotonically between the two endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port

open Set Real Metric Biarc
open Tip (east northward altitude)
open Bow.Shoulder (axis axis_dot)
open Latitude (belt widths)
open scoped RealInnerProductSpace Pointwise

variable {w d s t a b c r u v θ j m q : ℝ} {x y : Space} {z p : ℂ}

theorem slope (hw : w ∈ tiny) (ha : |a| ≤ w) (hb : |b| ≤ w) (h : a ≤ b) :
    0 ≤ sin b - sin a ∧ |cos b - cos a| ≤ 2*w*(sin b - sin a) := by
  have hi := abs_le.mp ha
  have hj := abs_le.mp hb
  have hs := sub_nonneg.mpr (Real.strictMonoOn_sin.monotoneOn
    (show a ∈ Icc (-(π/2)) (π/2) by constructor <;> linarith only [hi.1,hi.2,hw.2,pi_gt_three])
    (show b ∈ Icc (-(π/2)) (π/2) by constructor <;> linarith only [hj.1,hj.2,hw.2,pi_gt_three]) h)
  have hc : 1 ≤ cos b + cos a := by
    linarith only [(abs_le.mp (small_cos ha)).1,(abs_le.mp (small_cos hb)).1,
      (trig hw).2,hw.2]
  have hd : |sin b + sin a| ≤ 2*w := (abs_add_le ..).trans (by
    linarith only [(abs_sin_le_abs (x := a)).trans ha,(abs_sin_le_abs (x := b)).trans hb])
  refine ⟨hs,(le_mul_of_one_le_right (abs_nonneg (cos b-cos a)) hc).trans ?_⟩
  rw [← abs_of_nonneg (zero_le_one.trans hc),← abs_mul,show (cos b-cos a)*(cos b+cos a) =
    -((sin b+sin a)*(sin b-sin a)) by linarith only [sin_sq_add_cos_sq a,sin_sq_add_cos_sq b],
    abs_neg,abs_mul,abs_of_nonneg hs]
  exact mul_le_mul_of_nonneg_right hd hs

theorem rising (hw : w ∈ tiny) (ha : |a| ≤ w) (hb : |b| ≤ w) (h : a ≤ b)
    (hx : ‖x‖ = 1) (hd : 0 ≤ sin d) :
    (2*w ≤ northward s x → altitude d (s+a) x ≤ altitude d (s+b) x) ∧
    (northward s x ≤ -(2*w) → altitude d (s+b) x ≤ altitude d (s+a) x) := by
  obtain ⟨hs,hc⟩ := slope hw ha hb h
  have hv := mul_le_mul hc (east_le hx s) (abs_nonneg _) (mul_nonneg
    (by linarith only [hw.1]) hs)
  rw [← abs_mul,mul_one,abs_le] at hv
  rw [altitude,altitude,Tip.east_add,Tip.east_add]
  constructor
  · intro hi
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (by linarith only [hv.1,mul_le_mul_of_nonneg_right hi hs]) hd)
  intro hi
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (by linarith only [hv.2,mul_le_mul_of_nonneg_right hi hs]) hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port
end
