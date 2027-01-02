module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Blocked
import Mathlib.Tactic.Linarith

/-! A single displacement resolves all obstructions while moving the
chart centre by at most one and a half protected radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Polar

open Spherical
open Spherical.Atlas (Space)
open Spherical.Mixed (Graph)
open Spherical.Mixed.Graph
open MeasureTheory Finset
open scoped Classical

variable {D B R : ℝ} {z : Space} {g u : Graph}
    {i j : Fin g.word.1}

variable (hD : 2 ≤ D) (hB : 1 ≤ B) (hp : g.Protected D B)
    (hs : ∀ i, D*g.finalScale B i ≤ 1) (h : Leading D B z g i)
include hD hB hs h

theorem Leading.near :
    dist (candidate D B i.val g) z ≤ 3/2 * (D*g.finalScale B i) := by
  have hi := final_pos (g := g) hB i
  have hh := (displaced_bound (g.norm_point i)
    (mul_nonneg (zero_le_two.trans hD) hi.le) (hs i)).2
  let p := displaced (g.point i) (D*g.finalScale B i)
  change dist (g.point i) p ≤ _ at hh
  have hb := h.1
  unfold Blocked at hb
  rw [candidate,dite_eq_left i.isLt,← dist_neg_neg,neg_neg]
  change dist p (-z) ≤ _
  have ht := dist_triangle p (g.point i) (-z)
  rw [dist_comm p (g.point i)] at ht
  linarith only [ht,hh,hb]

include hp in
theorem Leading.clear : g.Clearance (D/2) B (candidate D B i.val g) := by
  have hd := one_le_two.trans hD
  have hi := final_pos (g := g) hB i
  let p := displaced (g.point i) (D * g.finalScale B i)
  obtain ⟨h₁,h₂⟩ := displaced_bound (g.norm_point i)
    (mul_nonneg (zero_le_one.trans hd) hi.le) (hs i)
  change _ ≤ dist (g.point i) p at h₁
  change dist (g.point i) p ≤ _ at h₂
  intro j
  rw [candidate,dite_eq_left i.isLt,neg_neg]
  change _ ≤ dist (g.point j) p
  by_cases he : i = j
  · subst j
    linarith only [h₁]
  have hj := final_pos (g := g) hB j
  have h₃ := dist_triangle (g.point i) (g.point j) p
  have h₄ := dist_triangle_right (g.point i) (g.point j) p
  rcases hp he with hj'|hj'|hj'
  · unfold Separate at hj'
    linarith only [hj',h₂,h₄,mul_pos (one_pos.trans_le hd) hj]
  · exact (h.outer hD hB j hj').elim
  unfold Enclosed at hj'
  rw [dist_comm (g.point j) (g.point i)] at hj'
  linarith only [hj',h₁,h₃,hole_le (g := g) hd hB i,
    mul_le_mul_of_nonneg_right hD hi.le,mul_pos (one_pos.trans_le hd) hj]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Polar
end
