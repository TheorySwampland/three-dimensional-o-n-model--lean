module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Integrable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! On a single pair of equal radii, the angular derivative needs only the work and the isolated error at the half opening. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo

open MeasureTheory Filter Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open StatisticalMechanics
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p x : ℝ}

open UniqueCFT.Selection.WingMotion (cost paired_step)

theorem jump (hν : IsFreeBoundaryState betaChi ν) {b : ℝ}
    (hb : b ∈ Ioc 0 (1/16:ℝ)) (t : ℝ) :
    Radial.endpoint (entropy ν) b t t - Radial.endpoint (entropy ν) (b/2) t t ≤
      32*π * work (entropy ν) b t + 4*π * error (entropy ν) (b/2) t := by
  obtain ⟨_,hg,_⟩ := force_data hν
  have hs := Plane.strip hν
  have hd := discrepancy_le hs (Plane.reflection hν) (Probe.Straight.Side.exterior hν)
    (exp_pos t) hb
  have hm := mul_le_mul_of_nonneg_left (paired_step hs hg (exp_pos t) (exp_pos t) hb)
    (mul_pos pi_pos (add_pos (exp_pos t) (exp_pos t))).le
  have hc : π * (exp t + exp t) *
      (cost (entropy ν) (exp t) (exp t) b / exp t + cost (entropy ν) (exp t) (exp t) b / exp t)
      = 4*π * cost (entropy ν) (exp t) (exp t) b := by
    field_simp
    ring
  rw [hc] at hm
  unfold UniqueCFT.Selection.WingMotion.cost at hm
  simp only [Radial.endpoint,loopProfile,work,error]
  linarith only [hm,mul_le_mul_of_nonneg_left hd pi_pos.le]

theorem angle (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p) (hp' : p ≤ 1/2)
    (hx : exp x < 1/16) (t : ℝ) :
    p * (Radial.mean (entropy ν) (exp x) t t -
      mix p (fun b => Radial.mean (entropy ν) b t t) x) ∈ Icc 0
        (128*π * mix p (fun b => work (entropy ν) b t) x +
          16*π * mix p (fun b => error (entropy ν) (b/2) t) x) := by
  obtain ⟨_,hg,_⟩ := force_data hν
  have hs := Plane.strip hν
  have hm : Measurable (fun b => Radial.mean (entropy ν) b t t) :=
    (Radial.mean_measurable hs).comp (show Measurable (fun b : ℝ => ((t,t),b)) by fun_prop)
  obtain ⟨hi,hn,hj⟩ := fixed (t := t) (u := t) (Radial.sector hs hg) hp hp' hm
    (fun b hb => Variation.disks hs hg hb t t) hx
  refine ⟨hn,hj.trans ?_⟩
  have hw := (work_integrable hν hp hx.le t).const_mul (32*π)
  have he := (half_integrable hν hp hx.le t).const_mul (4*π)
  have h := integral_mono_ae hi (hw.add he) (by
    filter_upwards [Potential.Power.support p] with z hz
    exact jump hν ⟨mul_pos (exp_pos x) hz.1,
      (mul_le_of_le_one_right (exp_pos x).le hz.2).trans hx.le⟩ t)
  rw [integral_add' hw he,integral_const_mul,integral_const_mul] at h
  unfold Potential.Power.Jump.cost mix
  refine (mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 4 by norm_num)).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo
end
