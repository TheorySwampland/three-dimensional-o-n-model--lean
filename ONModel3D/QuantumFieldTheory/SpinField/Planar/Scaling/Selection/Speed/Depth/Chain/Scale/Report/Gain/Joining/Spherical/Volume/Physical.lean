module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Global

/-! Each position and both endpoint scales are recorded in physical chord units, independently of the chart used to read the graph. -/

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


def point (g : Graph) (i : Fin g.word.1) :=
  Atlas.chart (g.pole i) (g.word.2 i).center

def initialScale (g : Graph) (i : Fin g.word.1) :=
  Atlas.unit (g.word.2 i).center * (g.word.2 i).first

def finalScale (g : Graph) (B : ℝ) (i : Fin g.word.1) :=
  Atlas.unit (g.word.2 i).center * (g.word.2 i).last B

def gap (g : Graph) (D : ℝ) := Atlas.Gap.total g.point g.initialScale D

def Safe (g : Graph) (B : ℝ) (w : Space) :=
  ∀ i, g.finalScale B i ≤ dist (g.point i) (-w)

theorem norm_point (g : Graph) (i : Fin g.word.1) : ‖g.point i‖ = 1 :=
  Atlas.chart_norm _ _

theorem initial_pos (g : Graph) (i : Fin g.word.1) : 0 < g.initialScale i :=
  mul_pos (Atlas.unit_pos _) (g.word.2 i).first_pos

theorem initial_le (hB : 1 ≤ B) (i : Fin g.word.1) :
    g.initialScale i ≤ g.finalScale B i :=
  mul_le_mul_of_nonneg_left ((g.word.2 i).first_le hB) (Atlas.unit_pos _).le

theorem Safe.chart (h : g.Safe B w) (hB : 1 ≤ B) (hw : ‖w‖ = 1) (i : Fin g.word.1) :
    Atlas.chart w ((g.place w).2 i).center = g.point i := by
  have he : (g.word.2 i).center ∈ Atlas.openDomain (g.pole i) w :=
    dist_pos.mp (((g.initial_pos i).trans_le (initial_le hB i)).trans_le (h i))
  change Atlas.chart w (item _ _ _).center = _
  rw [center]
  exact Atlas.chart_change (g.unit i) hw he

theorem place_initial (g : Graph) (w : Space) (i : Fin g.word.1) :
    Atlas.unit ((g.place w).2 i).center * ((g.place w).2 i).first = g.initialScale i := by
  simp only [place,center,first,scale,initialScale]
  rw [← mul_assoc,mul_comm (Atlas.unit _),div_mul_cancel₀ _ (Atlas.unit_pos _).ne']

theorem place_final (g : Graph) (B : ℝ) (w : Space) (i : Fin g.word.1) :
    Atlas.unit ((g.place w).2 i).center * ((g.place w).2 i).last B = g.finalScale B i := by
  simp only [place,center,last,scale,finalScale]
  rw [← mul_assoc,mul_comm (Atlas.unit _),div_mul_cancel₀ _ (Atlas.unit_pos _).ne']

theorem count_place (g : Graph) (w : Space) :
    count (g.place w).2 = count g.word.2 :=
  Finset.sum_congr rfl fun _ _ => marks _ _ _

end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
