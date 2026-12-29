module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Incidence.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Incidence.Right
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Path.Front
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! The lower slope can be increased before each advance. At the
final angle the right-angle comparison bounds the accumulated flux. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Angle

open MeasureTheory Set Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Inner.Polygon Shoulder.Corner
open Incidence

variable {S : Finset Sweep.Site → ℝ} {M T H m m' A b : ℝ} {f Y : ℝ → ℝ}

theorem W_mono (hs : StripEntropy S M) (hT : 0 < T) (hH : 0 < H)
    (hf : Incidence.Profile H f) (hm : m ≤ m') (A B : ℝ) :
    Incidence.W S T H m A B f ≤ Incidence.W S T H m' A B f :=
  integral_mono (integrable_F hs.site hf.1 T H m A B)
    (integrable_F hs.site hf.1 T H m' A B) fun _ => mono_lower hs hT hH hf hm le_rfl

theorem W_nonneg (hs : StripEntropy S M) (hf : Measurable f) (T H m A B : ℝ) :
    0 ≤ Incidence.W S T H m A B f :=
  integral_nonneg fun _ => F_nonneg hs hf T H m _

private theorem slope_le (hb : b ∈ Ioc (0:ℝ) (1/100)) : tan (1/5-b) ≤ 1/4 := by
  have hx : 0 ≤ 1/5-b := by linarith only [hb.2]
  have hs : 1/5-b ≤ 1/5 := sub_le_self _ hb.1.le
  have hc : 4/5 ≤ cos (1/5-b) := by
    linarith only [one_sub_sq_div_two_le_cos (x := 1/5-b),pow_le_pow_left₀ hx hs 2]
  rw [tan_eq_sin_div_cos,div_le_iff₀ (by linarith only [hc] : 0 < cos (1/5-b))]
  linarith only [sin_le hx,hs,hc]

theorem W_bound (hs : StripEntropy S M) (hceil : stripRate S T ≤ stripCeiling S)
    (hA : 0 < A) (hb : b ∈ Ioc (0:ℝ) (1/100)) (hT : 4*A ≤ T) (hH : 0 < H) (N : ℝ)
    (hY : ∀ r ∈ Icc (b*A) (4*A), ∀ H > 0, stripGap S r + Force.F S r H (r/4) ≤ Y r)
    (hi : IntegrableOn Y (Ioo (b*A) (4*A))) :
    Incidence.W S T H (tan (1/5-b)) (b*A) (4*A) (Path.bend b N (1/5)) ≤
      ∫ r in Ioo (b*A) (4*A), Y r := by
  have hf := Path.bend_profile H b N (1/5)
  refine setIntegral_mono_on (integrable_F hs.site hf.1 T H _ _ _) hi measurableSet_Ioo ?_
  intro r hr
  have hr' := (mul_pos hb.1 hA).trans hr.1
  refine (F_le_force hs hceil hr' (hr.2.le.trans hT) hH hf (slope_le hb) ?_).trans
    (hY r ⟨hr.1.le,hr.2.le⟩ H hH)
  intro y hy
  refine le_trans ?_ (le_max_left _ _)
  refine mul_nonneg hy.1.le ?_
  rw [cot_eq_cos_div_sin]
  exact div_nonneg (by linarith only [one_sub_sq_div_two_le_cos (x := 1/5)])
    (sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith only [pi_gt_three])).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Angle
end
