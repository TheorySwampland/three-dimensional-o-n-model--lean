module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift.Volume
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Compact real windows transported by the full diamond flow
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift

open Critical QFTInfra.Foundation Inversion ConformalFieldTheory.Ward
open UniqueCFT.Diamond (minkowski time)
open scoped Real Topology ContDiff


open Set Metric Filter

variable {x : Point 2} {f : RealTest} (Δ : ℝ) (hf : Inside region f) (s : ℝ)

def weighted (Δ : ℝ) (f : RealTest) (p : ℝ × Point 2) :=
  flowFactor p.1 p.2 ^ (3 - Δ) * f (flowPoint p.1 p.2)

theorem weighted_smooth (Δ : ℝ) (f : RealTest) {p : ℝ × Point 2} (h : p.2 ∈ region) :
    ContDiffAt ℝ ∞ (weighted Δ f) p :=
  ((factor_smooth (p := p) (denom_pos _ h).ne').rpow_const_of_ne (factor_pos _ h).ne').mul
    (f.smooth'.contDiffAt.comp p (ConformalFieldTheory.Ward.point_smooth (denom_pos _ h).ne'))

def carried (Δ : ℝ) (f : RealTest) (s : ℝ) :=
  region.indicator (fun x => weighted Δ f (s, x))

include hf

theorem image_compact :
    IsCompact (flowPoint (-s) '' tsupport ⇑f) :=
  hf.1.isCompact.image_of_continuousOn
    fun _ hx => (differentiable_at _ (hf.2 hx)).continuousAt.continuousWithinAt

theorem carried_support :
    tsupport (carried Δ f s) ⊆ flowPoint (-s) '' tsupport ⇑f := by
  refine closure_minimal ?_ (image_compact hf s).isClosed
  intro x hx
  change region.indicator (fun y => weighted Δ f (s,y)) x ≠ 0 at hx
  have hr : x ∈ region := by
    by_contra h
    exact hx (indicator_of_notMem h _)
  rw [indicator_of_mem hr] at hx
  exact ⟨flowPoint s x, subset_tsupport ⇑f (right_ne_zero_of_mul hx), inverse s hr⟩

theorem carried_inside : tsupport (carried Δ f s) ⊆ region := by
  refine (carried_support Δ hf s).trans ?_
  rintro _ ⟨y, hy, rfl⟩
  exact moves _ (hf.2 hy)

theorem carried_compact : HasCompactSupport (carried Δ f s) :=
  (image_compact hf s).of_isClosed_subset (isClosed_tsupport _) (carried_support Δ hf s)

theorem carried_smooth : ContDiff ℝ ∞ (carried Δ f s) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ tsupport (carried Δ f s)
  · have hr := carried_inside Δ hf s hx
    apply ((weighted_smooth Δ f (p := (s,x)) hr).comp x
      (contDiffAt_const.prodMk contDiffAt_id)).congr_of_eventuallyEq
    filter_upwards [region_open.eventually_mem hr] with y hy
    exact indicator_of_mem hy _
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hx)

def action : RealTest :=
  (carried_compact Δ hf s).toSchwartzMap (carried_smooth Δ hf s)

theorem action_inside : Inside region (action Δ hf s) :=
  ⟨carried_compact Δ hf s, carried_inside Δ hf s⟩

theorem action_apply (hx : x ∈ region) :
    action Δ hf s x = flowFactor s x ^ (3 - Δ) * f (flowPoint s x) :=
  indicator_of_mem hx (fun y => weighted Δ f (s,y))

theorem action_zero : action Δ hf 0 = f := by
  refine SchwartzMap.ext fun x => ?_
  by_cases hx : x ∈ region
  · simp [action_apply Δ hf 0 hx]
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hx ((action_inside Δ hf 0).2 h)),
      image_eq_zero_of_notMem_tsupport (fun h => hx (hf.2 h))]

def core : Set (Point 2) := region ∩ ball 0 (1/8)

omit hf in
theorem core_nhds : core ∈ 𝓝 (0 : Point 2) :=
  inter_mem region_nhds (ball_mem_nhds _ (by norm_num))

theorem germ (h : Inside core f) :
    ∀ᶠ t : ℝ in 𝓝 0, action Δ hf t = flow Δ t f := by
  have hs : tsupport ⇑f ⊆ closedBall 0 (1/8) := h.2.trans (inter_subset_right.trans ball_subset_closedBall)
  filter_upwards [eventually_formula (isCompact_closedBall (0 : Point 2) 1) (by norm_num : (1:ℝ)/8 < 1/4),
    eventually_support region_open hf.2] with t ht hr
  refine SchwartzMap.ext fun x => ?_
  by_cases hx : x ∈ region
  · exact (action_apply Δ hf t hx).trans (ht Δ f hs x (norm_small hx)).symm
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hx ((action_inside Δ hf t).2 h)),
      image_eq_zero_of_notMem_tsupport (fun h => hx (hr Δ h))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift
end
