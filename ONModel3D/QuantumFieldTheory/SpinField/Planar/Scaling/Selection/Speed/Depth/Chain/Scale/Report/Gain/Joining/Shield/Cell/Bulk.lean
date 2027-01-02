module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cell.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Valid
import Mathlib.Tactic.Linarith

/-! An insertion inside the core remains on the new site with its enlarged but still separated radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Cell

open MeasureTheory Finset Network Network.Flow
open Network.Flow.Mark.Tree (nodes nodes_join mem_nodes)
open Network.Volume (Space)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start
open Acceleration.Start.Transfer.Bulk (Size)
open Acceleration.Start.Local (site region cap tone)
open Trace.Component (Remote)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ}
    {u r v b K : ℝ} {X U : Finset Site} {i : Site} {j : Item}
    {w z p : Flow.Family} {y : Space}

theorem wide (hu : r/2 ≤ u) (hg : u+v < r) : v+3*margin r u v ≤ u := by
  unfold margin
  linarith only [hu,hg]

theorem room (hf : Fit F) (hb : Size F u r b) : r/2 < u :=
  (lt_add_of_pos_right _ (mul_pos (Room.of_fit hf).pos hb.positive)).trans hb.room

theorem thin (h : Room.Ample F T K) (hs : Contact.Setup F T u) (hb : Size F u r b)
    (hgap : F.protect * b ≤ margin r u v) (hw : Carrier F v r {i} w)
    (hy : y ∈ core r u v i) (hd : (w,y) ∈ Transfer.Bulk.domain F T) :
    Passage.SiteInput F T K (v+3*margin r u v) r {i} w (Transfer.Bulk.ball F T b w y) := by
  have ht := (mul_pos (Room.of_fit hs.fit).pos hb.positive).trans_le hgap
  have hm := Transfer.Bulk.entry h.margins hs.fit hb.positive hw.1 hd
  have hk : Passage.Kept F (v+3*margin r u v) r i (Transfer.Bulk.ball F T b w y) := by
    have he := mul_le_mul_of_nonneg_left
      ((Local.tone_le F (Transfer.Bulk.bound_one F T) hb.positive w y).trans (Local.cap_le b w y))
      (Room.of_fit hs.fit).pos.le
    change ‖WithLp.ofLp y-r • embed i‖ < v+2*margin r u v at hy
    change ‖WithLp.ofLp y-r • embed i‖ + F.protect *
      (Local.tone F (Transfer.Bulk.bound F T) b w y).val < _
    linarith only [he,hgap,hy]
  exact ⟨⟨hw.enlarge (by linarith only [ht]) (Subset.refl _),i,mem_singleton_self _,hk⟩,
    h.soundAt hs.fit hs.templates (q := Transfer.Bulk.ball F T b w y)
      ⟨F.octave (Local.cap b w y / Transfer.Bulk.bound F T),rfl⟩ hw.2.1 hm,hm⟩

theorem small_setup (hs : Contact.Setup F T u) (hu : r/2 ≤ u) (hg : u+v < r) :
    Contact.Setup F T (v+3*margin r u v) :=
  ⟨hs.ample,hs.fit,hs.templates,(wide hu hg).trans hs.small⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Cell
end
