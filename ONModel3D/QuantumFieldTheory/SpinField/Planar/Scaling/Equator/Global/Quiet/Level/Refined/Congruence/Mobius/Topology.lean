module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Mobius.Map
public import Mathlib.Topology.Separation.Hausdorff

/-! Use the inverse map on an open neighborhood of the image. Relative compactness keeps both maps away from their poles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence.Mobius

open Metric Real Set
open scoped ComplexConjugate Topology Pointwise

variable {a b k r s t θ α : ℝ} {z w c d : ℂ}


namespace Small

variable (h : Small a b)
include h

theorem injective : InjOn (map a b) (ball 0 4) := by
  intro z hz w hw he
  have hh {u : ℂ} (hu : u ∈ ball (0:ℂ) 4) : ‖u‖ ≤ 5 :=
    (mem_ball_zero_iff.mp hu).le.trans (by norm_num)
  exact (h.undo (hh hz)).symm.trans ((congrArg (map (-a) (-b)) he).trans (h.undo (hh hw)))

theorem opened {A : Set ℂ} (hs : A ⊆ ball 0 4) (ho : IsOpen A) :
    IsOpen (map a b '' A) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z,hz,rfl⟩
  have hh : ‖z‖ < 4 := mem_ball_zero_iff.mp (hs hz)
  have he : ‖z‖ ≤ 5 := hh.le.trans (by norm_num)
  have hv : ‖map a b z‖ < 5 := by linarith only [hh,h.norm_le he]
  have hm := h.neg.continuous (hv.le.trans (by norm_num))
  have ha : map (-a) (-b) (map a b z) ∈ A := by rwa [h.undo he]
  filter_upwards [hm.preimage_mem_nhds (ho.mem_nhds ha),
    (isOpen_ball (α := ℂ)).mem_nhds (mem_ball_zero_iff.mpr hv)] with w hw h₁
  exact ⟨_,hw,by simpa only [neg_neg] using h.neg.undo (mem_ball_zero_iff.mp h₁).le⟩

theorem closed {A : Set ℂ} (hs : A ⊆ ball 0 4) :
    closure (map a b '' A) = map a b '' closure A := by
  refine (image_closure_of_isCompact (isBounded_ball.subset hs).isCompact_closure ?_).symm
  intro z hz
  have hh : ‖z‖ ≤ 4 := by
    have he := closure_ball_subset_closedBall (closure_mono hs hz)
    rwa [mem_closedBall,dist_zero_right] at he
  exact (h.continuous (hh.trans (by norm_num))).continuousWithinAt

end Small

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence.Mobius
end
