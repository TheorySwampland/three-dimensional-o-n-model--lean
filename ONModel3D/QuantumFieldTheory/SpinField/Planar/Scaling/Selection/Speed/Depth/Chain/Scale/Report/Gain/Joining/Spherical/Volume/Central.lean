module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Split

/-! For a local terminal cluster charge only the gap up to the cap radius, uniformly as the physical scale tends to zero. -/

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


theorem Cap.small_gap (h : g.Cap B s w) (hw : ‖w‖ = 1) (hB : 1 ≤ B)
    (hr : 0 < s) (hs : s ≤ 1/2) :
    gaps (g.place w).2 (breadth B (g.place w).2) ≤
      125 * (g.gap s + Atlas.Gap.outerCost * Real.log 4) := by
  have he : Atlas.chart w ∘ (fun i : Fin g.word.1 => ((g.place w).2 i).center) = g.point :=
    funext ((h.safe hw (by linarith)).chart hB hw)
  have hx (i : Fin g.word.1) : radius ((g.place w).2 i).center ≤ 2 :=
    (h.radius_le hw (by linarith) hB hr.le i).trans (by linarith only [hs])
  have ht := Atlas.Gap.small (x := fun i : Fin g.word.1 => ((g.place w).2 i).center)
    (t := fun i => ((g.place w).2 i).first) hw hx g.initial_pos
    (fun i => (g.place_initial w i).symm.trans_le
      (mul_le_of_le_one_left ((g.place w).2 i).first_pos.le (Atlas.unit_le _)))
    (show 4*s ≤ 2 from by linarith)
  rw [he] at ht
  have hd := Atlas.Gap.extend hw (fun i => (h i).1) g.initial_pos hr
    (show s ≤ 4*s by linarith)
  rw [mul_div_cancel_right₀ _ hr.ne'] at hd
  norm_num at ht
  exact (omega_mono (fun i => ((g.place w).2 i).first_pos)
    (h.spread hw (by linarith) hB hr.le)).trans (ht.trans (mul_le_mul_of_nonneg_left hd (by norm_num)))

theorem Protected.local_readable (h : g.Protected D B) (hc : g.Cap B s w)
    (hw : ‖w‖ = 1) (hD : 16*A ≤ D) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hr : 0 < s) (hs : D*s ≤ 1) :
    g.Clearance (D/2) B w ∧ Legal A B (g.place w).2 ∧
      gaps (g.place w).2 (breadth B (g.place w).2) ≤
        125 * (g.gap s + Atlas.Gap.outerCost * Real.log 4) := by
  have hs' : s ≤ 1 := (le_mul_of_one_le_left hr.le (by linarith : 1 ≤ D)).trans hs
  have h₀ := hc.clear hw hs' (by linarith) (show D/2*s ≤ 1 by linarith)
  exact ⟨h₀,h.legal h₀ hD hA hB hw,hc.small_gap hw hB hr (by linarith [mul_le_mul_of_nonneg_right (by linarith : 2 ≤ D) hr.le])⟩

end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
