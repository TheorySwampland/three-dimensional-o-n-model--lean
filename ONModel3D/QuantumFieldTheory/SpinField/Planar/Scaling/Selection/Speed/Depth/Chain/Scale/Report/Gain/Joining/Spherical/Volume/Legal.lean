module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Enclosed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Avoidance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Reading

/-! An admissible common chart exists for the full graph, with a one-time comparison of its gap cost. The chart is chosen independently of the upper integration scale. -/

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


theorem Protected.legal (h : g.Protected D B) (hc : g.Clearance (D/2) B w)
    (hD : 16*A ≤ D) (hA : 1 ≤ A) (hB : 1 ≤ B) (hw : ‖w‖ = 1) :
    Legal A B (g.place w).2 := by
  intro i j hij
  exact (h hij).imp (fun he => he.place hc hD hA hB hw)
    (Or.imp (fun he => he.place hc hD hA hB hw) fun he => he.place hc hD hA hB hw)

theorem Protected.readable (h : g.Protected D B) (hD : 16*A ≤ D) (hA : 1 ≤ A)
    (hB : 1 ≤ B) (hs : ∀ i, D * g.finalScale B i ≤ 1) :
    ∃ w, ‖w‖ = 1 ∧ g.Clearance (D/2) B w ∧ Legal A B (g.place w).2 ∧
      ∀ R : ℝ, 0 < R → R ≤ 1 →
        gaps (g.place w).2 (breadth B (g.place w).2) ≤
          2048 * g.gap R + Atlas.Gap.allowance * (R^3)⁻¹ := by
  obtain ⟨w,hw,hc⟩ := h.avoid (by linarith) hB hs
  have hg := hc.safe (by linarith) hB
  exact ⟨w,hw,hc,h.legal hc hD hA hB hw,fun _ hd hd' => hg.global_gap hB hw hd hd'⟩

end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
