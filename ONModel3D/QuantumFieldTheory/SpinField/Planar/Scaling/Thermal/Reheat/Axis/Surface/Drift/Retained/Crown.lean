module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Crown
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Crown
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The common site bound controls all thermal crown prices in the moving seam estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Retained.Crown

open Equator Equator.Loop Equator.Loop.Time Equator.Loop.Time.Retained Equator.Loop.Time.Retained.Crown
open Real Equator.Loop.Probe.Straight.Crown
open Equator.Loop.Probe.Straight.Leakage (labels seam extent_bounds)

open Filter Set MeasureTheory
open UniqueCFT.Geometry.Crown UniqueCFT.Geometry.Crown.Layout
open UniqueCFT.Entropy UniqueCFT.Entropy.Partition UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner.Polygon UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle
open Equator.Window.Pulse

open UniqueCFT.Selection UniqueCFT.Selection.Loop
open StatisticalMechanics
open Equator.Loop.Probe.Straight
open Equator.Loop.Time.Solo.Side (price_add price_scale arm_nonneg arm_measurable transfer)

variable {α : ℝ}

theorem bound (hI : Input) (ha : 0 < α) (_ha' : α < 1/64) :
    ∃ C ≥ (0:ℝ), ∀ τ : Length.Band, ∀ (n : ℕ), 256 ≤ n → ∀ w ∈ Ioc (0:ℝ) 1, 1000 ≤ (n:ℝ)*w → ∀ t,
      Weighted α (fun u => ∫ x in labels, seam (Surface.entropy τ) n w u x) t ∧
      smooth α (fun u => ∫ x in labels, seam (Surface.entropy τ) n w u x) t ≤
        C * (n:ℝ)^(4+2*α) * (1+smooth α (Tube.arm (Surface.entropy τ) 1) t) := by
  obtain ⟨C,d,a⟩ := hI.panels
  have hC := a.nonneg
  let T := Equator.Loop.Probe.Straight.Crown.rate siteBound C d 0
  have hT : 0 ≤ T := rate_nonneg hC le_rfl _ _
  have hl := log_pos one_lt_two
  have hF : 0 ≤ exp (α*log 2) / log 2 := by positivity
  refine ⟨(exp (α*log 2) / log 2)*16*(T+16*(1000:ℝ)^α),by positivity,?_⟩
  intro τ n hn w hv hnw t
  have hs := Surface.strip τ
  have hw := a.bound τ
  let A := Equator.Loop.Probe.Straight.Crown.rate (Surface.entropy τ {0}) C d 0
  have hA : 0 ≤ A := rate_nonneg hC le_rfl _ _
  have hAT : A ≤ T := by
    unfold A T Equator.Loop.Probe.Straight.Crown.rate Equator.Loop.Probe.Straight.Crown.price
    gcongr
    exact Surface.singleton τ
  have hn' : 0 < n := by omega
  have hY := Drift.Prefix.arm hI τ ha t
  have hm := arm_measurable hs
  have hp := arm_nonneg hs
  have hd : Weighted α (fun u => Tube.arm (Surface.entropy τ) 1 (u+delay n)) t ∧
      smooth α (fun u => Tube.arm (Surface.entropy τ) 1 (u+delay n)) t ≤
        exp (α * |delay n|)*smooth α (Tube.arm (Surface.entropy τ) 1) t := by
    simpa only [Weighted,smooth,add_right_comm t (delay n)] using
      And.intro (hY.shift ha hm (delay n)) (hY.shift_le ha hm hp (le_refl |delay n|))
  have hc : smooth α (fun _ => A) t ≤ A := by
    rw [smooth,integral_mul_const,kernel_mass ha,one_mul]
  have hg := price_scale (by positivity : 0 ≤ 16*(n:ℝ)^4)
    (price_add ⟨weighted_const ha A t,hc⟩ (price_scale (by norm_num : (0:ℝ) ≤ 16) hd))
  let Y := fun u => ∫ x in labels, seam (Surface.entropy τ) n w u x
  have hme : Measurable Y := (Leakage.measurable_seam _ hn' w).stronglyMeasurable.integral_prod_right.measurable
  have hn₀ (u : ℝ) : 0 ≤ Y u := by
    rw [show Y u = Equator.Loop.Probe.Straight.Crown.mean (Surface.entropy τ) n w (exp u) from (mean_exp ..).symm]
    exact mean_nonneg hs hn hv.1 hnw (exp_pos _)
  have hi (x : ℝ) : IntegrableOn Y (Icc x (x + log 2)) := by
    have hu := Leakage.integrable_seam hs hn' w 0 (⌈|x|+1⌉₊)
    simp only [zero_add] at hu
    refine hu.mono_set (Icc_subset_Icc ?_ ?_)
    · linarith only [Nat.le_ceil (|x|+1),neg_le_abs x]
    · linarith only [Nat.le_ceil (|x|+1),le_abs_self x,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have ht := transfer ha hme hn₀ hi hg.1 (tile_bound (Surface.partition τ) (Surface.entropy_translation τ) hC hw hn hv hnw)
  have hnY := smooth_nonneg ha hp t
  refine ⟨ht.1,ht.2.trans ((mul_le_mul_of_nonneg_left hg.2 hF).trans
    ((factor_bound hn ha hnY hA hF).trans ?_))⟩
  gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Retained.Crown
end
