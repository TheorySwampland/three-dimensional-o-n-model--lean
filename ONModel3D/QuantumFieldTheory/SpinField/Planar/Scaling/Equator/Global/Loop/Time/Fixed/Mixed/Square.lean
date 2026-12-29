module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Pi.Bounds

/-! Two monotone edges of a radial square. Both edge increments have
the same free primitive, and all of their remaining growth is paid by
the work on the diagonal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Mixed

open Filter MeasureTheory Real Set StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open UniqueCFT.Selection.WingMotion (freeSlope)
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p x b t u : ℝ}

open UniqueCFT.Selection.WingMotion (payment_nonneg)
open Shoulder (payment)

theorem work_pos (hν : IsFreeBoundaryState betaChi ν) (hb : b ∈ Ioc (0:ℝ) (1/16)) (s : ℝ) :
    0 ≤ work (entropy ν) b s :=
  payment_nonneg (Plane.strip hν) (exp_pos s) _ hb.1
    (by linarith only [hb.2,pi_gt_three])

private theorem edge (hν : IsFreeBoundaryState betaChi ν) (hb : b ∈ Ioc (0:ℝ) (1/16))
    (htu : t ≤ u) (y : ℝ) :
    π/2 * (∫ s in t..u, freeSlope (entropy ν) b s) ≤
      Radial.mean (entropy ν) b u y - Radial.mean (entropy ν) b t y := by
  obtain ⟨hi,hg,_,hf⟩ := force_data hν
  obtain ⟨_,_,hc,_,hw⟩ := Prior.rectangle
  have he := Probe.Straight.Side.exterior hν
  obtain ⟨_,hd,hh⟩ := Radial.half_bound (Plane.box hν) (Plane.strip hν) he hc hw
  rw [Variation.increment (Plane.strip hν) he hd hh hi hg hf hb (by norm_num)]
  refine le_add_of_nonneg_right (mul_nonneg pi_pos.le ?_)
  exact intervalIntegral.integral_nonneg htu fun s _ =>
    payment_nonneg (Plane.strip hν) (exp_pos s) _ hb.1 (by linarith only [hb.2,pi_gt_three])

theorem square (hν : IsFreeBoundaryState betaChi ν) (hb : b ∈ Ioc (0:ℝ) (1/16))
    (htu : t ≤ u) :
    |Radial.mean (entropy ν) b t u - Radial.mean (entropy ν) b t t| ≤
      π/2 * (∫ s in t..u, |freeSlope (entropy ν) b s|) +
        2*π * (∫ s in t..u, work (entropy ν) b s) := by
  have h₁ := edge hν hb htu t
  rw [Variation.symmetric (force_data hν).2.1 hb u t] at h₁
  have h₂ := edge hν hb htu u
  have h₃ := plane hν hb t u
  unfold flux at h₃
  rw [intervalIntegral.integral_add ((slope_integrable hν b t u).const_mul π)
    ((price_integrable hν hb t u).const_mul (2*π)),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h₃
  have hi := intervalIntegral.abs_integral_le_integral_abs htu
    (μ := volume) (f := freeSlope (entropy ν) b)
  have hl := mul_le_mul_of_nonneg_left (abs_le.mp hi).1 pi_pos.le
  have hr := mul_le_mul_of_nonneg_left (abs_le.mp hi).2 pi_pos.le
  have hw := mul_nonneg pi_pos.le
    (intervalIntegral.integral_nonneg (μ := volume) htu (fun s _ => work_pos hν hb s))
  exact abs_le.mpr ⟨by linarith only [h₁,hl,hw],by linarith only [h₂,h₃,hr]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Mixed
end
