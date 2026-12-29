module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Crown.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Side.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Prefix.Base
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Averaged seam cost with a measured unit arm and a polynomial mesh loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained.Crown

open Real Probe.Straight.Crown
open Probe.Straight.Leakage (labels seam extent_bounds)

open Filter Set MeasureTheory
open UniqueCFT.Geometry.Crown UniqueCFT.Geometry.Crown.Layout
open UniqueCFT.Entropy UniqueCFT.Entropy.Partition UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner.Polygon UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle
open Window.Pulse


open UniqueCFT.Selection UniqueCFT.Selection.Loop
open StatisticalMechanics
open NonGaussian (betaChi)
open Plane (entropy)
open Probe.Straight
open Solo.Side (price_add price_scale arm_nonneg arm_measurable transfer)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α : ℝ}

private theorem factor_bound {n : ℕ} (hn : 256 ≤ n) (ha : 0 < α)
    {E A F : ℝ} (hE : 0 ≤ E) (hA : 0 ≤ A) (hF : 0 ≤ F) :
    F * (16*(n:ℝ)^4 * (A + 16*(exp (α * |delay n|)*E))) ≤
      (F*16*(A+16*(1000:ℝ)^α)) * (n:ℝ)^(4+2*α) * (1+E) := by
  have hn' : 1 ≤ (n:ℝ) := by linarith only [cast_large hn]
  have hp := zero_lt_one.trans_le hn'
  have he : exp (α * |delay n|) = (1000:ℝ)^α * (n:ℝ)^α := by
    rw [delay,abs_neg,abs_of_nonneg (log_nonneg (one_le_mul_of_one_le_of_one_le (by norm_num) hn')),
      mul_comm α,← rpow_def_of_pos (by positivity),mul_rpow (by norm_num) hp.le]
  have hm : 1 ≤ (n:ℝ)^(2*α) := one_le_rpow hn' (by positivity)
  have hl := rpow_le_rpow_of_exponent_le hn' (show α ≤ 2*α by linarith only [ha])
  have h₁ := mul_le_mul_of_nonneg_left hm hA
  have h₂ := mul_le_mul_of_nonneg_left hl (show 0 ≤ 16*(1000:ℝ)^α * E by positivity)
  rw [he,rpow_add hp,show (n:ℝ)^(4:ℝ) = (n:ℝ)^4 by norm_cast]
  calc
    _ ≤ F * (16*(n:ℝ)^4 * ((A+16*(1000:ℝ)^α) * (n:ℝ)^(2*α) * (1+E))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hF
      linarith only [h₁,h₂,show 0 ≤ A*(n:ℝ)^(2*α)*E by positivity,
        show 0 ≤ 16*(1000:ℝ)^α*(n:ℝ)^(2*α) by positivity]
    _ = _ := by ring

theorem bound (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α) (_ha' : α < 1/64) :
    ∃ C ≥ (0:ℝ), ∀ (n : ℕ), 256 ≤ n → ∀ w ∈ Ioc (0:ℝ) 1, 1000 ≤ (n:ℝ)*w → ∀ t,
      Weighted α (fun u => ∫ x in labels, seam (entropy ν) n w u x) t ∧
      smooth α (fun u => ∫ x in labels, seam (entropy ν) n w u x) t ≤
        C * (n:ℝ)^(4+2*α) * (1+smooth α (Tube.arm (entropy ν) 1) t) := by
  obtain ⟨C,d,hC,_,hw⟩ := Prior.rectangle
  have hs := Plane.strip hν
  let A := Probe.Straight.Crown.rate (entropy ν {0}) C d 0
  have hA : 0 ≤ A := rate_nonneg hC le_rfl _ _
  have hl := log_pos one_lt_two
  have hF : 0 ≤ exp (α*log 2) / log 2 := by positivity
  refine ⟨(exp (α*log 2) / log 2)*16*(A+16*(1000:ℝ)^α),by positivity,?_⟩
  intro n hn w hv hnw t
  have hn' : 0 < n := by omega
  have hY := Prefix.arm hν ha t
  have hm := arm_measurable hs
  have hp := arm_nonneg hs
  have hd : Weighted α (fun u => Tube.arm (entropy ν) 1 (u+delay n)) t ∧
      smooth α (fun u => Tube.arm (entropy ν) 1 (u+delay n)) t ≤
        exp (α * |delay n|)*smooth α (Tube.arm (entropy ν) 1) t := by
    simpa only [Weighted,smooth,add_right_comm t (delay n)] using
      And.intro (hY.shift ha hm (delay n)) (hY.shift_le ha hm hp (le_refl |delay n|))
  have hc : smooth α (fun _ => A) t ≤ A := by
    rw [smooth,integral_mul_const,kernel_mass ha,one_mul]
  have hg := price_scale (by positivity : 0 ≤ 16*(n:ℝ)^4)
    (price_add ⟨weighted_const ha A t,hc⟩ (price_scale (by norm_num : (0:ℝ) ≤ 16) hd))
  let Y := fun u => ∫ x in labels, seam (entropy ν) n w u x
  have hme : Measurable Y := (Leakage.measurable_seam _ hn' w).stronglyMeasurable.integral_prod_right.measurable
  have hn₀ (u : ℝ) : 0 ≤ Y u := by
    rw [show Y u = Probe.Straight.Crown.mean (entropy ν) n w (exp u) from (mean_exp ..).symm]
    exact mean_nonneg hs hn hv.1 hnw (exp_pos _)
  have hi (x : ℝ) : IntegrableOn Y (Icc x (x + log 2)) := by
    have hu := Leakage.integrable_seam hs hn' w 0 (⌈|x|+1⌉₊)
    simp only [zero_add] at hu
    refine hu.mono_set (Icc_subset_Icc ?_ ?_)
    · linarith only [Nat.le_ceil (|x|+1),neg_le_abs x]
    · linarith only [Nat.le_ceil (|x|+1),le_abs_self x,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have ht := transfer ha hme hn₀ hi hg.1 (tile_bound (Plane.box hν) (Plane.translation hν) hC hw hn hv hnw)
  exact ⟨ht.1,ht.2.trans ((mul_le_mul_of_nonneg_left hg.2 hF).trans
    (factor_bound hn ha (smooth_nonneg ha hp t) hA hF))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained.Crown
end
