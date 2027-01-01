module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Avoidance

/-! Every endpoint of a copied template remains in the return chart, including the rear endpoint of an inner cut. -/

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


theorem Clearance.near (hc : g.Clearance (D/2) B w)
    (hD : 16 ≤ D) (hB : 1 ≤ B) (hw : ‖w‖ = 1) (i : Fin g.word.1)
    (y : Point 2) (hy : radius (y-((g.place w).2 i).center) ≤ 4 * ((g.place w).2 i).last B) :
    dist (Atlas.chart w y) (g.point i) ≤ 8 * g.finalScale B i := by
  have hs := hc.safe (by linarith only [hD]) hB
  have hd := hc i
  rw [hs.pole_distance hB hw i] at hd
  have hp := final_pos (g := g) hB i
  have hl : 4 * g.finalScale B i ≤ g.slope w i := by
    linarith only [hd,mul_le_mul_of_nonneg_right hD hp.le]
  have he := mul_le_mul_of_nonneg_left hy (Atlas.unit_pos ((g.place w).2 i).center).le
  rw [mul_left_comm (Atlas.unit _),g.place_final] at he
  rw [← hs.chart hB hw i]
  exact (nearby hw (by positivity) hl he).trans_eq (by ring)

theorem Clearance.return_domain (hc : g.Clearance (D/2) B w) (he : g.Internal D B)
    (hD : 16 ≤ D) (hB : 1 ≤ B) (hw : ‖w‖ = 1) (i : Fin g.word.1)
    (y : Point 2) (hy : radius (y-((g.place w).2 i).center) ≤ 4 * ((g.place w).2 i).last B) :
    y ∈ Atlas.openDomain w (g.pole i) := by
  have h := hc.near hD hB hw i y hy
  intro eq
  rw [eq,dist_comm] at h
  exact (mul_lt_mul_of_pos_right (by linarith only [hD] : 8 < D)
    (final_pos hB i)).not_ge ((he i).trans h)

end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
