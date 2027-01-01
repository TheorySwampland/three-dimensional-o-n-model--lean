module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage.Gate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An exterior with the opposite cap admits the new local insertion in the original cell even if no original node remains there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage

open Network Network.Flow Network.Flow.Room
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Current.Multiple (norm_le_radius)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Carrier)
open Network.Volume (unitVolume unitVolume_pos)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {w u v : Flow.Family}
    {s q : Flow.Sphere} {a : Fin w.1} {x : Site} {X : Finset Site}
    {b r d D K : ℝ} {n k : ℕ} {i j : Item}
variable {y : Point 2} {m : Fin F.ends.count}

open Motor (capped opposite)

theorem edge_input (h : Ample F T K) (hf : Fit F) (hp : Slot.Placement F (1/3))
    (hw : Carrier F b r X w) (hc : Room.Cut F.protect F.ratio.val w s n a)
    (hj : Kept F b r x s) (hx : x ∈ X)
    (hy : ((outerPart F.ratio.val F.ratio.property s w,s),y) ∈ opposite F T false m) :
    SiteInput F T K b r X (capped F false m (outerPart F.ratio.val F.ratio.property s w,s))
      (edge F T s y) := by
  have hz : Pane F false (outerPart F.ratio.val F.ratio.property s w) s :=
    ⟨⟨hc.outer_legal,hc.tuned_outer hw.2.1⟩,hc.power hw.2.1,hc.outside⟩
  have hl := hz.lower hf hy
  have hu := hz.avoids h.margins hf hy
  have hv := hz.close hf hp m
  have he := edge_entry h hf hv.legal hu hl
  refine ⟨⟨outer hc hf hp hw hj hx m,x,hx,hj.inside hf ?_ (edge_fits h hf s)⟩,
    h.soundAt hf hp (edge_power ..) hv.tuned he,he⟩
  exact hy.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage
end
