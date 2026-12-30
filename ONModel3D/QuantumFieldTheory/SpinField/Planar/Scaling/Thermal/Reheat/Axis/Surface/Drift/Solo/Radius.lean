module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo.Work
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Radius
import Mathlib.Tactic.Linarith

/-! Control the free slope at each thermal radius from above and below. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo

open Equator Equator.Loop Equator.Loop.Time Equator.Loop.Time.Solo
open MeasureTheory Set Real StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.WingMotion
open UniqueCFT.Entropy.Sweep.Shoulder

variable {β : ℝ}

theorem lower (hI : Input) (τ : Length.Band) (hb : β ∈ Ioc (0:ℝ) (1/16)) (t : ℝ) :
    (∫ θ in Ioo (β/2) (π/2), Inner.fullProfile (Surface.entropy τ) (exp t) θ) -
      pairLog (Surface.entropy τ) t - β * pairLog (Surface.entropy τ) t -
      4*soloError (Surface.entropy τ) (exp t) β ≤ freeSlope (Surface.entropy τ) β t := by
  obtain ⟨_,_,hp⟩ := Drift.Bound.pair_at hI τ
  have h := freeSlope_lower (Surface.strip τ) (Surface.entropy_reflection τ) (Surface.Rim.exterior τ)
    (β := β) ⟨hb.1,by linarith only [hb.2]⟩ (hp t).1
  rwa [sweepError,log_exp] at h

theorem upper (hI : Input) (τ : Length.Band) (hb : β ∈ Ioc (0:ℝ) (1/16)) (t : ℝ) :
    freeSlope (Surface.entropy τ) β t ≤ 2*straightLog (Surface.entropy τ) t := by
  obtain ⟨_,_,hp⟩ := Drift.Bound.pair_at hI τ
  have h := Surface.strip τ
  have he := Surface.Rim.exterior τ
  have hβ : β < π := by linarith only [hb.2,pi_gt_three]
  have hd : 0 ≤ deficit (Surface.entropy τ) (exp t) β := by
    apply mul_nonneg (mul_nonneg two_pos.le (sq_nonneg _))
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    have ht := Ioc_subset_Icc_self hθ
    exact mul_nonneg (filletWeight_nonneg ⟨hb.1,hβ⟩ ht)
      (isolated_nonneg h he (exp_pos t) hb.1 hβ ht)
  obtain ⟨hl,hu⟩ := tangentFactor_bounds (β := β) ⟨hb.1, by linarith only [hb.2]⟩
  refine (sub_le_self _ (div_nonneg hd hb.1.le)).trans ?_
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ (hp t).1) (zero_le_one.trans hl)).trans
    (mul_le_mul_of_nonneg_right (hu.trans (by linarith only [hb.2])) (h.straight_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo
end
