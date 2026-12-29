module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge.Vertex
import Mathlib.Tactic.Linarith

/-! A half disk of radius ten times the strip half-width contains
the truncated strip when centered at a point of its upper edge.
The orientation is the same one used to read the central vertex. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge

open MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Inner.Polygon Shoulder.Corner

variable {S : Finset Sweep.Site → ℝ} {M R y : ℝ}

private theorem distance {w : ℂ} (hw : w ∈ face R (7*R) roof) (hy : |y| < R) :
    ‖w - mark y‖ < 10*R := by
  have ha : 0 ≤ roof w.im := div_nonneg (abs_nonneg _) (mul_pos two_pos projection_pos).le
  have h₁ : ‖w‖ < 8*R := by
    refine (Complex.norm_le_abs_re_add_abs_im w).trans_lt ?_
    rw [abs_of_pos (ha.trans_lt hw.2.1)]
    linarith only [hw.1, hw.2.2]
  have h₂ : ‖mark y‖ < 2*R :=
    (Complex.norm_le_abs_re_add_abs_im _).trans_lt
      (by change |roof y| + |y| < 2*R; linarith only [roof_bound hy, hy])
  exact (norm_sub_le _ _).trans_lt (by linarith only [h₁, h₂])

theorem middle (hs : StripEntropy S M) (he : ExteriorDecay S) (hy : y ∈ Ioo 0 R) :
    TwoSided.pressure S (Step.halfDisk (10*R)) 0 ≤ read S R (7*R) roof y := by
  let D := Step.halfDisk (10*R)
  let d := -rotation turn (mark y)
  let A := (fun w => rotation turn w + d) ⁻¹' D
  have ha : MeasurableSet A := (Step.window_halfDisk _).measurable.preimage
    ((rotation turn).continuous.measurable.add measurable_const)
  have hi : face R (7*R) roof ⊆ A := by
    intro w hw
    constructor
    · rw [Metric.mem_ball, dist_zero_right]
      change ‖rotation turn w + -rotation turn (mark y)‖ < 10*R
      rw [← sub_eq_add_neg, ← map_sub, LinearIsometryEquiv.norm_map]
      exact distance hw ((abs_of_pos hy.1).trans_lt hy.2)
    change (rotation turn w + -rotation turn (mark y)).im < 0
    rw [mark_rotated hy.1.le, Complex.add_im, Complex.neg_im, Complex.ofReal_im, neg_zero, add_zero]
    exact below hw
  have h := rootCost_motion (A := A) (B := D) S turn d (fun _ => Iff.rfl) (mark y)
  simp only [d, add_neg_cancel] at h
  rw [← rootCost_eq_twoSided hs.submod hs.site he (Step.window_halfDisk _)]
  exact h.trans_le (rootCost_antitone hs.submod hs.site (measurable_face measurable_roof _ _) ha hi _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge
