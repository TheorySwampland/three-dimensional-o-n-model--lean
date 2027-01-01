module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Ring.Support
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Telescope the compactly supported probe over annuli relative
to the curvature width. Every identity is finite at fixed depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Radial

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Source.Gate (width width_pos)
open scoped Topology

variable {t s u h R q a b r L : ℝ} {x : Point 2}

open Critical NonGaussian Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_one cut_zero cut_smooth)
open Source.Lattice (Window probe active_gap)

namespace Data

variable {d : Data} (e : d.Valid)
include e

def large (s : ℝ) (j : ℕ) := Source.Gate.width s * (2:ℝ)^j

def small (s : ℝ) (j : ℕ) := Source.Gate.width s / (2:ℝ)^j

def part (d : Data) (R u : ℝ) := ∫ x, cut R x * d.read u x

def shell (d : Data) (j : ℕ) :=
  d.band (large d.s (j+1)) + d.band (small d.s j)

def step (d : Data) (j : ℕ) (u : ℝ) :=
  (∫ x, d.slice (large d.s (j+1)) u x) + ∫ x, d.slice (small d.s j) u x

theorem slice_part (hu : 0 ≤ u) (R : ℝ) :
    (∫ x, d.slice R u x) = d.part R u - d.part (R/2) u := by
  rw [part,part,← integral_sub (cut_integrable e hu R) (cut_integrable e hu (R/2))]
  simp only [slice,Angular.shell,sub_mul]

theorem telescope (hu : 0 ≤ u) (N : ℕ) :
    ∑ j ∈ Finset.range N, d.step j u = d.part (large d.s N) u - d.part (small d.s N) u := by
  induction N with
  | zero => simp [large,small]
  | succ N ih =>
    have h₁ : large d.s (N+1)/2 = large d.s N := by rw [large,large,pow_succ]; ring
    have h₂ : small d.s (N+1) = small d.s N/2 := by rw [small,small,pow_succ]; ring
    rw [Finset.sum_range_succ,ih,step,slice_part e hu,slice_part e hu,h₁,h₂]
    ring

theorem integral_shell (N : ℕ) :
    (∫ u in (0:ℝ)..1, ∑ j ∈ Finset.range N, d.step j u) = ∑ j ∈ Finset.range N, d.shell j := by
  have hw := width_pos e.curve
  have hi (R : ℝ) (hr : 0 < R) :
      IntervalIntegrable (fun u => ∫ x, d.slice R u x) volume 0 1 :=
    (continuous_spatial e hr).intervalIntegrable_of_Icc zero_le_one
  have ha (j) := hi (large d.s (j+1)) (by unfold large; positivity)
  have hb (j) := hi (small d.s j) (by unfold small; positivity)
  rw [intervalIntegral.integral_finsetSum (f := d.step) (fun j _ => (ha j).add (hb j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact intervalIntegral.integral_add (ha j) (hb j)

theorem outside (h₁ : d.upper ≤ R) (u : ℝ) : d.part R u = ∫ x, d.read u x := by
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change cut R x*d.read u x = d.read u x
  by_cases h : d.read u x = 0
  · rw [h,mul_zero]
  rw [cut_one ((upper_pos e).trans_le h₁) ((upper_bound e h).trans h₁),one_mul]

theorem inside (hr : 0 < R) (h₁ : 4*R ≤ d.lower) (u : ℝ) : d.part R u = 0 := by
  have hh (x : Point 2) : cut R x*d.read u x = 0 := by
    by_cases h : d.read u x = 0
    · rw [h,mul_zero]
    rw [cut_zero hr (h₁.trans (lower_bound e h)),zero_mul]
  simp only [part,hh,integral_zero]

theorem eventual :
    ∀ᶠ N in atTop, d.value = ∑ j ∈ Finset.range N, d.shell j := by
  have hw := width_pos e.curve
  have hl := lower_pos e
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  filter_upwards [ht.eventually_ge_atTop (d.upper/Source.Gate.width d.s),
    ht.eventually_ge_atTop (4*Source.Gate.width d.s/d.lower)] with N h₁ h₂
  have ha : d.upper ≤ large d.s N := (div_le_iff₀' hw).mp h₁
  have hb : 4*small d.s N ≤ d.lower := by
    rw [small,← mul_div_assoc,div_le_iff₀ (by positivity)]
    exact (div_le_iff₀' hl).mp h₂
  rw [← integral_shell e,value_eq]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le zero_le_one] at hu
  change (∫ x, d.read u x) = ∑ j ∈ Finset.range N, d.step j u
  rw [telescope e hu.1,outside e ha,inside e (by unfold small; positivity) hb,sub_zero]

end Data
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Radial
end
