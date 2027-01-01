module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Separate

/-! Containment in a physical hole persists under the common chart. The pole margin controls both the displacement and the size of the inner item. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Network Network.Flow
open Atlas (Space)
open QFTInfra.Foundation (Point radius)
open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

variable {z w : Space} {r s d : ℝ}

namespace Graph

variable {g : Graph} {B D : ℝ}

variable {A : ℝ}

variable {i j : Fin g.word.1}

theorem Enclosed.ratio (h : g.Enclosed D B i j)
    (hc : g.Clearance (D/2) B w) (hD : 16*A ≤ D) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hw : ‖w‖ = 1) : g.slope w j ≤ 2*g.slope w i := by
  have hd : 1 ≤ D := by linarith
  have hs := hc.safe (by linarith) hB
  have hm : 4*g.finalScale B j ≤ g.slope w j :=
    (mul_le_mul_of_nonneg_right (show 4 ≤ 4*A by linarith)
      (final_pos hB j).le).trans (hc.margin hD hA hB hw j)
  unfold Enclosed at h
  linarith only [h,hs.compare hB hw i j,hm,hole_le (g := g) hd hB j,
    mul_pos (one_pos.trans_le hd) (final_pos (g := g) hB i),g.slope_pos w j]

theorem Enclosed.place (h : g.Enclosed D B i j)
    (hc : g.Clearance (D/2) B w) (hD : 16*A ≤ D) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hw : ‖w‖ = 1) :
    Within A B ((g.place w).2 i) ((g.place w).2 j) := by
  have hs := hc.safe (by linarith) hB
  have hr := h.ratio hc hD hA hB hw
  let L := ((g.place w).2 i).last B
  let t := radius (((g.place w).2 i).center - ((g.place w).2 j).center)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have h₁ : g.slope w j ^ 2 * t ≤ 2 * dist (g.point i) (g.point j) := by
    rw [← hs.chord hB hw i j]
    change _ ≤ 2*(g.slope w i * g.slope w j * t)
    linarith only [mul_le_mul_of_nonneg_right hr (mul_nonneg (g.slope_pos w j).le ht)]
  have h₂ : g.slope w j ^ 2 * L ≤ 4*g.finalScale B i := by
    rw [← g.slope_scale w B i]
    change _ ≤ 4*(g.slope w i^2*L)
    have hl : 0 ≤ L := (Item.last_pos hB _).le
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (g.slope_pos w j).le hr 2) hl]
  unfold Within
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (g.slope w j))
  rw [show g.slope w j ^ 2 * ((g.place w).2 j).hole A = g.holeScale A j from
    (congrArg (· * ((g.place w).2 j).hole A) (g.slope_sq w j)).trans (g.place_hole w A j)]
  change g.slope w j ^ 2 * (t + A*L) < _
  unfold Enclosed at h
  linarith only [h,h₁,mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans hA),
    mul_le_mul_of_nonneg_right (show 4*A ≤ D by linarith) (final_pos (g := g) hB i).le,
    g.hole_weaken (one_pos.trans_le hA) (by linarith : 4*A ≤ D) j,
    mul_pos (one_pos.trans_le hA) (final_pos (g := g) hB i),
    show 0 ≤ dist (g.point i) (g.point j) from dist_nonneg]

end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
