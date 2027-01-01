module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Slope

/-! Translate chord separation to strict Euclidean separation. The extra term from each new conformal unit is at most one eighth of the chord length. -/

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

theorem Clearance.margin (hc : g.Clearance (D/2) B w)
    (hD : 16*A ≤ D) (hA : 1 ≤ A) (hB : 1 ≤ B) (hw : ‖w‖ = 1)
    (i : Fin g.word.1) : 4*A * g.finalScale B i ≤ g.slope w i := by
  have hs := hc.safe (by linarith only [hD,hA]) hB
  have hh := hc i
  rw [hs.pole_distance hB hw i] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hD (final_pos (g := g) hB i).le]

theorem Clearance.bend (hc : g.Clearance (D/2) B w)
    (hD : 16*A ≤ D) (hA : 1 ≤ A) (hB : 1 ≤ B) (hw : ‖w‖ = 1)
    (i j : Fin g.word.1) :
    g.slope w i * g.slope w j * (A * ((g.place w).2 i).last B) ≤
      A * g.finalScale B i + dist (g.point i) (g.point j) / 8 := by
  have hs := hc.safe (by linarith only [hD,hA]) hB
  have hm := hc.margin hD hA hB hw i
  have hp := mul_pos (one_pos.trans_le hA) (final_pos (g := g) hB i)
  have he : A * g.finalScale B i * g.slope w j ≤
      g.slope w i * (A * g.finalScale B i + dist (g.point i) (g.point j) / 8) := by
    linarith only [mul_le_mul_of_nonneg_left (hs.compare hB hw i j) hp.le,
      mul_le_mul_of_nonneg_right hm (dist_nonneg : 0 ≤ dist (g.point i) (g.point j))]
  refine le_of_mul_le_mul_left ?_ (g.slope_pos w i)
  refine le_trans (le_of_eq ?_) he
  rw [← g.slope_scale w B i]
  ring

theorem Separate.place (h : g.Separate D B i j) (hc : g.Clearance (D/2) B w)
    (hD : 16*A ≤ D) (hA : 1 ≤ A) (hB : 1 ≤ B) (hw : ‖w‖ = 1) :
    Apart A B ((g.place w).2 i) ((g.place w).2 j) := by
  have hs := hc.safe (by linarith only [hD,hA]) hB
  have hl := hc.bend hD hA hB hw i j
  have hr := hc.bend hD hA hB hw j i
  rw [dist_comm (g.point j)] at hr
  unfold Separate at h
  unfold Apart
  apply lt_of_mul_lt_mul_left _ (mul_pos (g.slope_pos w i) (g.slope_pos w j)).le
  rw [hs.chord hB hw]
  linarith only [hl,hr,h,
    mul_le_mul_of_nonneg_right hD (final_pos (g := g) hB i).le,
    mul_le_mul_of_nonneg_right hD (final_pos (g := g) hB j).le,
    show 0 ≤ dist (g.point i) (g.point j) from dist_nonneg]

end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
