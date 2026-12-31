module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Packet
import Mathlib.Tactic.Ring

/-! The microscopic clearance is fixed by the mesh and its collar.
This choice leaves room for every template and every support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local

open Network Network.Flow MeasureTheory
open Letter.Period.Magnetic (N)
open Support (Fiber)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r U T b : ℝ} {X : Finset Site}

variable {m a : ℕ} {H δ γ : ℝ} {θ : Wide}

theorem mesh (g : Cluster.Scheme F u r H δ m a) (h : Slot.Room F u θ γ)
    (s : Slot.Placement F u) (ht : 1 ≤ T) :
    Placement F (r*(1/2+δ)) r u T (r*δ) := by
  have hr := g.geometry.step
  have hd := g.geometry.slack
  have hb := mul_pos hr hd
  have hs : r/2 + r*δ = r*(1/2+δ) := by ring
  refine ⟨h.fit,s,h.lower,h.upper,hr,hb,?_,ht,?_⟩
  · calc
      r*δ ≤ r/2 + r*δ := le_add_of_nonneg_left (half_pos hr).le
      _ = r*(1/2+δ) := hs
      _ ≤ u := g.room
      _ ≤ 2 := h.upper.le.trans (by norm_num)
  · refine le_trans ?_ hs.le
    exact add_le_add le_rfl (mul_le_of_le_one_right hb.le (h.upper.le.trans (by norm_num)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local
end
