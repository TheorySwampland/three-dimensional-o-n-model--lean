module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Arc.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Split the discarded arm at the polygon length. The common arc pays for
the decreasing residual profile on the entire remaining arm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner
open UniqueCFT.Entropy.Sweep.Inner.Saturation (armSecant)
open UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon
open Window.Pulse
open Front (mask mask_valid)

open UniqueCFT.Geometry.Crown (cut)

variable {S : Finset Sweep.Site → ℝ} {M w v b t x : ℝ} {n : ℕ}

def tip (a θ : ℝ) := 1 - mask a θ

theorem tip_test (a : ℝ) : AngleTest (tip a) := by
  refine AngleTest.complement (w := mask a) ⟨measurable_const.indicator measurableSet_Ioi,?_⟩
  intro θ _
  by_cases h : θ ∈ Ioi a
  · rw [mask,indicator_of_mem h]
    exact ⟨zero_le_one,le_rfl⟩
  rw [mask,indicator_of_notMem h]
  exact ⟨le_rfl,zero_le_one⟩

theorem profile_inequality (hs : StripEntropy S M)
    (hn : 2 ≤ n) (hw : 0 < w) (hnw : 1000 ≤ (n:ℝ)*w)
    (hb : 0 < b) (hcut : b ≤ cut n) (hx : x ∈ labels) (t : ℝ) :
    profileRemainder S (exp t) (tip (b/2)) w ≤
      2 * edge S n w t x + 2 * b * seam S n w t x := by
  have he := extent_bounds (t := t) hn hw hnw hx
  have hl := (show 0 ≤ w*exp t/16 by positivity).trans he.1
  have hm : ∀ θ ∈ Ioo 0 (π/2), tip (b/2) θ ≤ tipWeight b θ + 0 * (1:ℝ) := by
    intro θ _
    rw [zero_mul,add_zero]
    by_cases h : θ ∈ Ioi (b/2)
    · rw [tip,mask,indicator_of_mem h,sub_self]
      exact ((tipTest b).bounds θ (by exact (show 0 ≤ θ from (half_pos hb).le.trans (le_of_lt h)))).1
    have hu : θ ∈ Iio b := (le_of_not_gt h).trans_lt (half_lt_self hb)
    rw [tip,mask,indicator_of_notMem h,sub_zero,tipWeight,indicator_of_mem hu]
  have hg := profileRemainder_le hs (exp_pos t) (tip_test (b/2)) (tipTest b) unitTest hm hw.le
  rw [zero_mul,add_zero] at hg
  exact hg.trans (residual_le_cost hs (exp_pos t) hl he.2 (open_rounded n _ _)
    (tube_subset_rounded (by omega : 0 < n) hl _) hb.le hcut (cut_half hn))

theorem loss_split (hs : StripEntropy S M) (hf : FlipInvariant S)
    (hw : 0 < w) (hv : w ≤ v) (a t : ℝ) :
    loss S a v t ≤ w/v * loss S a w t + profileRemainder S (exp t) (tip a) w := by
  let R := profileRemainder S (exp t) (tip a)
  have hp := hw.trans_le hv
  have hm := (tip_test a).mask
  have hi (u : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) : IntegrableOn R (Ico u v) := by
    have hc : ContinuousOn R (Icc u v) := fun _ hx =>
      (profileRemainder_continuousAt hs hf (exp_pos t) hm (hu.trans hx.1)).continuousWithinAt
    exact (hc.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
  have hd : Disjoint (Ico 0 w) (Ico w v) :=
    Set.disjoint_left.mpr fun _ hx hy => (not_lt.mpr hy.1) hx.2
  have he (u : ℝ) (hu : 0 ≤ u) :
      loss S a u t = (∫ s in Ico 0 u, R s) / u := by
    rw [loss,armSecant,← show armLimit (back S a t) u = ∫ s in Ico 0 u, R s from
      armLimit_profile hs hf (exp_pos t) hm hu]
  have hI := hi w hw.le hv
  have hJ : IntegrableOn R (Ico 0 w) := (hi 0 le_rfl hp.le).mono_set (Ico_subset_Ico_right hv)
  have hbound : (∫ s in Ico w v, R s) ≤ (v-w)*R w := by
    have hc : IntegrableOn (fun _ => R w) (Ico w v) := integrableOn_const measure_Ico_lt_top.ne
    have h := setIntegral_mono_on hI hc measurableSet_Ico fun u hu =>
      profileRemainder_antitone hs hf (exp_pos t) hm hw.le (hw.le.trans hu.1) hu.1
    rwa [setIntegral_const,smul_eq_mul,volume_real_Ico,max_eq_left (sub_nonneg.mpr hv)] at h
  rw [he v hp.le,he w hw.le,← Ico_union_Ico_eq_Ico hw.le hv,
    setIntegral_union hd measurableSet_Ico hJ hI, div_le_iff₀ hp]
  have hn : 0 ≤ R w := profileRemainder_nonneg hs hf (exp_pos t) hm hw.le
  calc
    _ ≤ (∫ s in Ico 0 w, R s) + v * R w :=
      add_le_add le_rfl (hbound.trans (mul_le_mul_of_nonneg_right (sub_le_self _ hw.le) hn))
    _ = _ := by
      change _ = (w/v * ((∫ s in Ico 0 w, R s)/w) + R w) * v
      field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage
end
