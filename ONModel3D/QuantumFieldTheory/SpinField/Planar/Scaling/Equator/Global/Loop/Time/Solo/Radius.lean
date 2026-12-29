module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Bound.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Definition
public import UniqueCFT.Selection.PotentialFillet
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Exterior
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! # Free-slope bounds on the physical plane -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo

open MeasureTheory Set Real StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.WingMotion
open UniqueCFT.Entropy.Sweep.Shoulder
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {β : ℝ}

theorem lower (hν : IsFreeBoundaryState betaChi ν) (hb : β ∈ Ioc (0:ℝ) (1/16)) (t : ℝ) :
    (∫ θ in Ioo (β/2) (π/2), Inner.fullProfile (Plane.entropy ν) (exp t) θ) -
      pairLog (Plane.entropy ν) t - β * pairLog (Plane.entropy ν) t -
      4*soloError (Plane.entropy ν) (exp t) β ≤ freeSlope (Plane.entropy ν) β t := by
  obtain ⟨_,_,hp⟩ := Bound.pair hν
  have h := freeSlope_lower (Plane.strip hν) (Plane.reflection hν) (Probe.Straight.Side.exterior hν)
    (β := β) ⟨hb.1,by linarith only [hb.2]⟩ (hp t).1
  rwa [sweepError,log_exp] at h

theorem upper (hν : IsFreeBoundaryState betaChi ν) (hb : β ∈ Ioc (0:ℝ) (1/16)) (t : ℝ) :
    freeSlope (Plane.entropy ν) β t ≤ 2*straightLog (Plane.entropy ν) t := by
  obtain ⟨_,_,hp⟩ := Bound.pair hν
  have h := Plane.strip hν
  have he := Probe.Straight.Side.exterior hν
  have hβ : β < π := by linarith only [hb.2,pi_gt_three]
  have hd : 0 ≤ deficit (Plane.entropy ν) (exp t) β := by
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo
end
