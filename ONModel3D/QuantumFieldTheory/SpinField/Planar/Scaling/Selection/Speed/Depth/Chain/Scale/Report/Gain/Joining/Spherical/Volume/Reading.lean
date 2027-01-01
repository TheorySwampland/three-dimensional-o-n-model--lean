module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Small

/-! For the terminal scalar reading choose the chart only once. The large-chart bound is uniform over the admissible choices of pole. -/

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


theorem Safe.global_gap (h : g.Safe B w) (hB : 1 ≤ B) (hw : ‖w‖ = 1)
    (hd : 0 < D) (hd' : D ≤ 1) :
    gaps (g.place w).2 (breadth B (g.place w).2) ≤
      2048 * g.gap D + Atlas.Gap.allowance * (D^3)⁻¹ := by
  have he : Atlas.chart w ∘ (fun i : Fin g.word.1 => ((g.place w).2 i).center) = g.point :=
    funext (h.chart hB hw)
  have hp (i : Fin g.word.1) :
      Atlas.unit ((g.place w).2 i).center * ((g.place w).2 i).last B ≤
        dist (Atlas.chart w ((g.place w).2 i).center) (-w) := by
    rw [g.place_final,h.chart hB hw]
    exact h i
  have ht := Atlas.Gap.global_bound
    (x := fun i : Fin g.word.1 => ((g.place w).2 i).center)
    (t := fun i => ((g.place w).2 i).first) (l := fun i => ((g.place w).2 i).last B)
    hw g.initial_pos (fun i => (g.place_initial w i).ge)
    (fun _ => Item.first_le hB _) hp hd hd'
  rw [he] at ht
  exact ht

theorem Safe.small_gap (h : g.Safe B w) (hB : 1 ≤ B) (hw : ‖w‖ = 1)
    (hx : ∀ i : Fin g.word.1, radius ((g.place w).2 i).center ≤ r) (hd : D ≤ r) :
    gaps (g.place w).2 D ≤ (1+r^2)^3 * g.gap D := by
  have he : Atlas.chart w ∘ (fun i : Fin g.word.1 => ((g.place w).2 i).center) = g.point :=
    funext (h.chart hB hw)
  have ht := Atlas.Gap.small (x := fun i : Fin g.word.1 => ((g.place w).2 i).center) (t := fun i => ((g.place w).2 i).first)
    hw hx g.initial_pos (fun i => (g.place_initial w i).ge.trans
      (mul_le_of_le_one_left (Item.first_pos _).le (Atlas.unit_le _))) hd
  rw [he] at ht
  exact ht

end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
