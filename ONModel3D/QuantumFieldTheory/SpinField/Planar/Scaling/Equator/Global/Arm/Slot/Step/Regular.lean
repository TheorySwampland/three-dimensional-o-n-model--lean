module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Margin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Patch
import Mathlib.Tactic.Linarith

/-! # Smooth-margin condition for the actual tangency frame

The same parameter controls both the relative band thickness
and the scaled Lipschitz constant of the derivative on each margin.
The middle of the graph needs only measurability. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

namespace Frame

variable (F : Frame)

structure Margin (I : Set ℝ) (h : ℝ) : Prop where
  differentiable : ∀ x ∈ I, DifferentiableAt ℝ F.graph x
  bound : ∀ x ∈ I, |deriv F.graph x| ≤ 1
  lip : ∀ x ∈ I, ∀ y ∈ I, |deriv F.graph x - deriv F.graph y| * F.R ≤ h * |x-y|

structure Regular (h : ℝ) : Prop where
  width : 0 < F.R
  positive : 0 < F.e
  thin : F.e ≤ h*F.R
  small : h ≤ 1/8
  measurable : Measurable F.graph
  height : ∀ x, |x| ≤ 2*F.R → |F.graph x| ≤ F.R/2
  left : F.Margin (Icc (-(2*F.R)) (-F.R)) h
  right : F.Margin (Icc F.R (2*F.R)) h

end Frame

theorem regular (d : Side) (p : Pole) (hr : 0 < r) (hl : 0 < l) (hu : l ≤ 1/32) :
    (patch d p r l).Regular (4*l) := by
  have ht : l ≤ 1/4 := by linarith only [hu]
  refine ⟨by simp only [patch]; positivity,by simp only [patch]; positivity,
    ?_,by linarith only [hu],measurable_patch ..,fun x => height_bound d p hr hl ht,
    ⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · simp only [patch]
    linarith only [mul_pos (sq_pos_of_pos hl) hr]
  · exact fun _ hx => (left_at d p hr hl ht hx).differentiableAt
  · intro x hx
    rw [(left_at d p hr hl ht hx).deriv]
    exact slope_le hr (left_range hr hl ht hx)
  · intro x hx y hy
    rw [(left_at d p hr hl ht hx).deriv,(left_at d p hr hl ht hy).deriv]
    have h := slope_lip hr (left_range hr hl ht hx) (left_range hr hl ht hy)
    rw [add_sub_add_right_eq_sub] at h
    simp only [patch]
    linarith only [mul_le_mul_of_nonneg_left h hl.le,mul_nonneg hl.le (abs_nonneg (x-y))]
  · exact fun _ hx => (right_at d p hr hl hx).differentiableAt
  · intro x hx
    rw [(right_at d p hr hl hx).deriv,abs_zero]
    exact zero_le_one
  intro x hx y hy
  rw [(right_at d p hr hl hx).deriv,(right_at d p hr hl hy).deriv,
    sub_self,abs_zero,zero_mul]
  positivity

theorem tips_of_regular (hs : Submodular S) (he : ExteriorMonotone S) (hb : SiteBound S b)
    {C L : ℝ} (hC : 0 < C)
    (h : ∀ (F : Frame) (a : ℝ), F.Regular a → L ≤ F.R → F.reading S ≤ C*a) :
    Buffer.Tips S := by
  refine tips_of_patch hs he hb (C := 4*C) (L := 8*L/3)
    (by positivity) (show (0:ℝ) < 1/32 by norm_num) ?_
  rintro d p r hr l ⟨hl,hu⟩ hL
  have hR : L ≤ (patch d p r l).R := by simp only [patch]; linarith only [hL]
  exact (h _ _ (regular d p hr hl hu) hR).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step
end
