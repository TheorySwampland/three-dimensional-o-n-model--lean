module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Occurrence.Root

/-! The new shell contains its own lower endpoint. It therefore has a closer item than every item on the other side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Occurrence

open Network Network.Flow Finset MeasureTheory
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Network.Flow.Room (slot_eq markSet mem_markSet pair_mark)
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start
open Acceleration.Start.Transfer (Values)
open QFTInfra.Foundation (Point)
open scoped Classical
variable {κ : Type} {F : Frame κ} {T : Tuning κ} {u r K : ℝ}
    {X U : Finset Site} {w z v : Flow.Family} {n k m l : ℕ} {i j : Item}

variable {y : Point 2}

theorem clearance_join (hw : w.1 ≠ 0) (hz : z.1 ≠ 0)
    (he : nodes z = nodes w ∪ nodes v)
    (h : ∀ j ∈ nodes v, clearance w y ≤ QFTInfra.Foundation.radius (y-j.center)) :
    clearance z y = clearance w y := by
  apply le_antisymm
  · refine Room.clearance_ge hw fun a => ?_
    have hj : w.2 a ∈ nodes z := he.symm ▸ mem_union_left _ (mem_nodes.mpr ⟨a,rfl⟩)
    obtain ⟨b,hb⟩ := mem_nodes.mp hj
    rw [← hb]
    exact Room.clearance_le y b
  refine Room.clearance_ge hz fun b => ?_
  have hj : z.2 b ∈ nodes w ∪ nodes v := he ▸ mem_nodes.mpr ⟨b,rfl⟩
  rcases mem_union.mp hj with hj|hj
  · obtain ⟨a,ha⟩ := mem_nodes.mp hj
    rw [← ha]
    exact Room.clearance_le y a
  exact (h _ hj).trans (le_max_left ..)

theorem shells_iff (F : Frame κ) (T : Tuning κ) (n : ℕ)
    (hl : Contact.leg z l = Contact.leg w m) :
    ((Contact.entry l z,n),y) ∈ F.shells T ↔ ((Contact.entry m w,n),y) ∈ F.shells T := by
  simp only [Frame.shells,Set.mem_ofPred_eq,Contact.entry,Flow.root,hl]

theorem clearance_far (h : Side F u r X U v) (hs : Contact.Setup F T u)
    (hw : Carrier F u r X w) (hm : IsPoint w m)
    (hy : ((Contact.entry m w,n),y) ∈ F.shells T) (hj : j ∈ nodes v) :
    clearance (F.husk T (Contact.entry m w,n)) y ≤ QFTInfra.Foundation.radius (y-j.center) := by
  obtain ⟨_,ha⟩ := hs.ample
  let i := Contact.leg w m
  have hi : i ∈ nodes w :=
    mem_nodes.mpr ⟨⟨m,hm.1⟩,(slot_eq w ⟨m,hm.1⟩ 0).symm⟩
  have he := h.remote.apart hw hi hj
  rw [Apart] at he
  have hc := ha.margins.contact hs.fit hy
  have ht := (Passage.shell_clearance ha.margins hs.fit
    (Passage.entry_clear hw hs.fit hm) hy).2.2
  refine ht.trans (hc.small.trans ?_)
  let s := Room.bottom F.ratio (Contact.entry m w).2.1 n
  have h₁ : QFTInfra.Foundation.radius (y-i.center) < s.2.val / 2 := hc.near
  have h₂ : s.2.val ≤ i.first := hc.small
  have h₃ := mul_le_mul_of_nonneg_right (Room.of_fit hs.fit).protect i.first_pos.le
  have h₄ := mul_le_mul_of_nonneg_left (i.first_le F.ratio_ge) (Room.of_fit hs.fit).pos.le
  have h₅ := mul_pos (Room.of_fit hs.fit).pos (j.last_pos F.ratio_ge)
  change i.first ≤ _
  linarith only [he,h₁,h₂,h₃,h₄,h₅,i.first_pos,
    Room.triangle i.center y j.center,radius_flip i.center y]

theorem around_eq (h : Side F u r X U v) (hs : Contact.Setup F T u)
    (hw : Carrier F u r X w) (hz : Carrier F u r U z) (he : nodes z = nodes w ∪ nodes v)
    (hm : IsPoint w m) (hl : IsPoint z l) (hi : Contact.leg z l = Contact.leg w m)
    (hy : ((Contact.entry m w,n),y) ∈ F.shells T) :
    F.around T.fine (F.husk T (Contact.entry l z,n)) y =
      F.around T.fine (F.husk T (Contact.entry m w,n)) y := by
  obtain ⟨_,ha⟩ := hs.ample
  have hu := (Passage.shell_clearance ha.margins hs.fit (Passage.entry_clear hw hs.fit hm) hy).1
  have hv := (Passage.shell_clearance ha.margins hs.fit (Passage.entry_clear hz hs.fit hl)
    ((shells_iff F T n hi).mpr hy)).1
  have hc : clearance (F.husk T (Contact.entry l z,n)) y =
      clearance (F.husk T (Contact.entry m w,n)) y :=
    clearance_join hu hv (word_added h hs.fit hw he T hm hi n)
      (fun _ hj => clearance_far h hs hw hm hy hj)
  rw [Frame.around,Frame.around,hc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Occurrence
end
