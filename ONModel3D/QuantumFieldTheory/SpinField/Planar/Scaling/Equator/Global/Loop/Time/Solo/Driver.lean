module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Mask

/-! Compare the unsmoothed driver with the retained radial part. The work is kept separate until the last scalar inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo

open MeasureTheory Filter Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open StatisticalMechanics
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p x : ℝ}

open UniqueCFT.Selection UniqueCFT.Selection.Loop
open UniqueCFT.Selection.WingMotion (freeSlope)

variable {α C t : ℝ}

theorem driver_lower (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (t : ℝ) :
    π * (signal (entropy ν) (q p (exp x)) t - pairLog (entropy ν) t -
      exp x * pairLog (entropy ν) t - 4 * mix p (fun b => error (entropy ν) b t) x) +
      2*π * mix p (fun b => work (entropy ν) b t) x ≤ driver (entropy ν) p x t := by
  have hf := Reserve.slope_integrable hν hp hx t
  have hw := work_integrable hν hp hx t
  have h : driver (entropy ν) p x t =
      π*mix p (fun b => freeSlope (entropy ν) b t) x +
        2*π*mix p (fun b => work (entropy ν) b t) x := by
    unfold driver mix flux
    rw [integral_add (hf.const_mul π) (hw.const_mul (2*π)),
      integral_const_mul,integral_const_mul]
  rw [h]
  exact add_le_add (mul_le_mul_of_nonneg_left (Reserve.radius hν hp hx t) pi_pos.le) le_rfl

theorem mask_expand (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α) {ε : ℝ}
    (he : 0 < ε) (C p t : ℝ) :
    Weighted α (signal (entropy ν) (mask C p ε)) t ∧
      smooth α (signal (entropy ν) (mask C p ε)) t =
        smooth α (signal (entropy ν) (q p ε)) t -
          C*(p+ε^(1/12:ℝ))*smooth α (signal (entropy ν) (cap p ε)) t := by
  have hq := q_weighted hν ha p (log ε) t
  have hc := cap_weighted hν ha p (log ε) t
  rw [exp_log he] at hq hc
  have h := funext (Mask.expand (Plane.strip hν) C he p)
  rw [h]
  exact ⟨weighted_diff hq (hc.scale _),
    (smooth_diff hq (hc.scale _)).trans (congrArg (_ - ·) (smooth_scale ..))⟩

theorem mask_lower (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α)
    {ε : ℝ} (hC : 0 ≤ C) (hp : 0 < p) (he : ε ∈ Ioc (0:ℝ) 1)
    (hc : C*(p+ε^(1/12:ℝ)) ≤ 1/2) (t : ℝ) :
    1/2 * smooth α (signal (entropy ν) (q p 1)) t ≤
      smooth α (signal (entropy ν) (mask C p ε)) t := by
  have hq := q_weighted hν ha p 0 t
  rw [exp_zero] at hq
  rw [← smooth_scale]
  exact smooth_mono ha (hq.scale _) (mask_expand hν ha he.1 C p t).1
    (Mask.lower (Plane.strip hν) hC hp he hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo
end
