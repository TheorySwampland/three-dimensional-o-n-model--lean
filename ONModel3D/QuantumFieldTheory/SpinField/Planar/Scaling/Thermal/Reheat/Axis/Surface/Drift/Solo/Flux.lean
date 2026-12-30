module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Angle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Driver
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Flux

/-! Separate the smoothed angular work and error in the two derivatives of the thermal potential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo

section

open Equator Equator.Loop Equator.Loop.Time Equator.Loop.Time.Solo
open MeasureTheory Filter Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open StatisticalMechanics

variable {p x : ℝ}

open UniqueCFT.Selection.WingMotion (cost paired_step)

theorem jump (hI : Input) (τ : Length.Band) {b : ℝ}
    (hb : b ∈ Ioc 0 (1/16:ℝ)) (t : ℝ) :
    Radial.endpoint (Surface.entropy τ) b t t - Radial.endpoint (Surface.entropy τ) (b/2) t t ≤
      32*π * work (Surface.entropy τ) b t + 4*π * error (Surface.entropy τ) (b/2) t := by
  obtain ⟨_,hg,_⟩ := force_data hI τ
  have hs := Surface.strip τ
  have hd := discrepancy_le hs (Surface.entropy_reflection τ) (Surface.Rim.exterior τ)
    (exp_pos t) hb
  have hm := mul_le_mul_of_nonneg_left (paired_step hs hg (exp_pos t) (exp_pos t) hb)
    (mul_pos pi_pos (add_pos (exp_pos t) (exp_pos t))).le
  have hc : π * (exp t + exp t) *
      (cost (Surface.entropy τ) (exp t) (exp t) b / exp t + cost (Surface.entropy τ) (exp t) (exp t) b / exp t)
      = 4*π * cost (Surface.entropy τ) (exp t) (exp t) b := by
    field_simp
    ring
  rw [hc] at hm
  unfold UniqueCFT.Selection.WingMotion.cost at hm
  simp only [Radial.endpoint,loopProfile,work,error]
  linarith only [hm,mul_le_mul_of_nonneg_left hd pi_pos.le]

theorem angle (hI : Input) (τ : Length.Band) (hp : 0 < p) (hp' : p ≤ 1/2)
    (hx : exp x < 1/16) (t : ℝ) :
    p * (Radial.mean (Surface.entropy τ) (exp x) t t -
      mix p (fun b => Radial.mean (Surface.entropy τ) b t t) x) ∈ Icc 0
        (128*π * mix p (fun b => work (Surface.entropy τ) b t) x +
          16*π * mix p (fun b => error (Surface.entropy τ) (b/2) t) x) := by
  obtain ⟨_,hg,_⟩ := force_data hI τ
  have hs := Surface.strip τ
  have hm : Measurable (fun b => Radial.mean (Surface.entropy τ) b t t) :=
    (Radial.mean_measurable hs).comp (show Measurable (fun b : ℝ => ((t,t),b)) by fun_prop)
  obtain ⟨hi,hn,hj⟩ := fixed (t := t) (u := t) (Radial.sector hs hg) hp hp' hm
    (fun b hb => Variation.disks hs hg hb t t) hx
  refine ⟨hn,hj.trans ?_⟩
  have hw := (work_integrable hI τ hp hx.le t).const_mul (32*π)
  have he := (half_integrable hI τ hp hx.le t).const_mul (4*π)
  have h := integral_mono_ae hi (hw.add he) (by
    filter_upwards [Potential.Power.support p] with z hz
    exact jump hI τ ⟨mul_pos (exp_pos x) hz.1,
      (mul_le_of_le_one_right (exp_pos x).le hz.2).trans hx.le⟩ t)
  rw [integral_add' hw he,integral_const_mul,integral_const_mul] at h
  unfold Potential.Power.Jump.cost mix
  refine (mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 4 by norm_num)).trans_eq ?_
  ring

end

section

open Equator Equator.Loop Equator.Loop.Time Equator.Loop.Time.Solo
open MeasureTheory Filter Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open StatisticalMechanics

variable {p x : ℝ}

open UniqueCFT.Selection UniqueCFT.Selection.Loop
open UniqueCFT.Selection.WingMotion (freeSlope)

variable {α C t : ℝ}

theorem driver_lower (hI : Input) (τ : Length.Band) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (t : ℝ) :
    π * (signal (Surface.entropy τ) (q p (exp x)) t - pairLog (Surface.entropy τ) t -
      exp x * pairLog (Surface.entropy τ) t - 4 * mix p (fun b => error (Surface.entropy τ) b t) x) +
      2*π * mix p (fun b => work (Surface.entropy τ) b t) x ≤ driver (Surface.entropy τ) p x t := by
  have hf := Drift.Solo.Reserve.slope_integrable hI τ hp hx t
  have hw := work_integrable hI τ hp hx t
  have h : driver (Surface.entropy τ) p x t =
      π*mix p (fun b => freeSlope (Surface.entropy τ) b t) x +
        2*π*mix p (fun b => work (Surface.entropy τ) b t) x := by
    unfold driver mix flux
    rw [integral_add (hf.const_mul π) (hw.const_mul (2*π)),
      integral_const_mul,integral_const_mul]
  rw [h]
  exact add_le_add (mul_le_mul_of_nonneg_left (Drift.Solo.Reserve.radius hI τ hp hx t) pi_pos.le) le_rfl

theorem mask_expand (hI : Input) (τ : Length.Band) (ha : 0 < α) {ε : ℝ}
    (he : 0 < ε) (C p t : ℝ) :
    Weighted α (signal (Surface.entropy τ) (mask C p ε)) t ∧
      smooth α (signal (Surface.entropy τ) (mask C p ε)) t =
        smooth α (signal (Surface.entropy τ) (q p ε)) t -
          C*(p+ε^(1/12:ℝ))*smooth α (signal (Surface.entropy τ) (cap p ε)) t := by
  have hq := q_weighted hI τ ha p (log ε) t
  have hc := cap_weighted hI τ ha p (log ε) t
  rw [exp_log he] at hq hc
  have h := funext (Mask.expand (Surface.strip τ) C he p)
  rw [h]
  exact ⟨weighted_diff hq (hc.scale _),
    (smooth_diff hq (hc.scale _)).trans (congrArg (_ - ·) (smooth_scale ..))⟩

theorem mask_lower (hI : Input) (τ : Length.Band) (ha : 0 < α)
    {ε : ℝ} (hC : 0 ≤ C) (hp : 0 < p) (he : ε ∈ Ioc (0:ℝ) 1)
    (hc : C*(p+ε^(1/12:ℝ)) ≤ 1/2) (t : ℝ) :
    1/2 * smooth α (signal (Surface.entropy τ) (q p 1)) t ≤
      smooth α (signal (Surface.entropy τ) (mask C p ε)) t := by
  have hq := q_weighted hI τ ha p 0 t
  rw [exp_zero] at hq
  rw [← smooth_scale]
  exact smooth_mono ha (hq.scale _) (mask_expand hI τ ha he.1 C p t).1
    (Mask.lower (Surface.strip τ) hC hp he hc)

end

section

open Equator Equator.Loop Equator.Loop.Time Equator.Loop.Time.Solo
open MeasureTheory Filter Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open StatisticalMechanics

variable {p x : ℝ}

open UniqueCFT.Selection UniqueCFT.Selection.Loop

variable {α C t : ℝ}

theorem smooth_driver (hI : Input) (τ : Length.Band) (ha : 0 < α)
    (hp : 0 < p) (hx : exp x ≤ 1/16)
    (hu : Paid (Surface.entropy τ) α C p x id t) :
    π * (smooth α (signal (Surface.entropy τ) (q p (exp x))) t - smooth α (pairLog (Surface.entropy τ)) t -
      exp x * smooth α (pairLog (Surface.entropy τ)) t -
        4 * smooth α (fun u => mix p (fun b => error (Surface.entropy τ) b u) x) t) +
        2*π * smooth α (fun u => mix p (fun b => work (Surface.entropy τ) b u) x) t ≤
      smooth α (driver (Surface.entropy τ) p x) t := by
  have hq := q_weighted hI τ ha p x t
  have hs := strip_weighted hI τ ha t
  have hw := work_weighted hI τ ha hp hx t
  have he : Weighted α (fun u => mix p (fun b => error (Surface.entropy τ) b u) x) t := hu.1
  have hd := (driver_weighted hI τ ha hp hx).all ha (driver_measurable hI τ hp x) t
  have h₁ := weighted_diff hq hs
  have h₂ := weighted_diff h₁ (hs.scale (exp x))
  have h₃ := weighted_diff h₂ (he.scale 4)
  have h := smooth_mono ha ((h₃.scale π).add (hw.scale (2*π))) hd (driver_lower hI τ hp hx)
  rwa [smooth_sum (h₃.scale π) (hw.scale (2*π)),smooth_scale,smooth_scale,
    smooth_diff h₂ (he.scale 4),smooth_diff h₁ (hs.scale (exp x)),smooth_diff hq hs,
    smooth_scale,smooth_scale] at h

theorem smooth_angle (hI : Input) (τ : Length.Band) (ha : 0 < α)
    (hp : 0 < p) (hp' : p ≤ 1/2) (hx : exp x < 1/16)
    (hv : Paid (Surface.entropy τ) α C p x (fun b => b/2) t) :
    smooth α (fun u => angleRate (Surface.entropy τ) p (u,x)) t ≤
      128*π * smooth α (fun u => mix p (fun b => work (Surface.entropy τ) b u) x) t +
        16*π * smooth α (fun u => mix p (fun b => error (Surface.entropy τ) (b/2) u) x) t := by
  have hw := (work_weighted hI τ ha hp hx.le t).scale (128*π)
  have he := hv.1.scale (16*π)
  have h := smooth_mono ha (angle_weighted hI τ ha hp hx.le t) (hw.add he)
    (fun u => (angle hI τ hp hp' hx u).2)
  rwa [smooth_sum hw he,smooth_scale,smooth_scale] at h

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo
end
