module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Component.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage.Carrier

/-! A diagram carried by the separated region is strictly beyond every occupied ball on the first side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark)
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Acceleration.Start
open Network.Flow.Room (slot_eq)
open scoped Classical

variable {κ I Z J Q : Type} {F : Frame κ} {T : Tuning κ}
    {u r B C K : ℝ} {X Y V : Finset Site} {a η θ : Wide}
    {w v : Flow.Family} {m l n : ℕ}

open Stress.Fixed.Construction.Mesh.Root (embed)
open Network.Flow.Room (of_fit)
open QFTInfra.Foundation (radius)
open Precision.Circuit.Board (RoomFor)
variable {U : Finset Site} {q : Flow.Sphere} {i j : Item}

def Remote (F : Frame κ) (u r : ℝ) (X : Finset Site) (v : Flow.Family) : Prop :=
  ∀ x ∈ X, ∀ j ∈ nodes v, u + F.protect * j.last F.ratio.val < ‖j.center - r • embed x‖

theorem remote (h : RoomFor r u u u X Y U) (hv : Carrier F u r Y v) :
    Remote F u r X v := by
  intro x hx j hj
  obtain ⟨k,rfl⟩ := mem_nodes.mp hj
  obtain ⟨y,hy,he⟩ := hv.2.2 k
  have ht := dist_triangle (r • embed x) (v.2 k).center (r • embed y)
  rw [dist_comm (r • embed x) (v.2 k).center] at ht
  simp only [dist_eq_norm] at ht
  linarith only [ht,he,h.gap x hx y hy]

namespace Remote

variable (h : Remote F u r X v)
include h

theorem center {x : Site} (hx : x ∈ X) (hq : Passage.Kept F u r x q)
    (hj : j ∈ nodes v) :
    F.protect*q.2.val + F.protect*j.last F.ratio.val < QFTInfra.Foundation.radius (q.1 - j.center) := by
  have ht := norm_sub_le_norm_sub_add_norm_sub j.center q.1 (r • embed x)
  rw [norm_sub_rev j.center q.1] at ht
  unfold Passage.Kept at hq
  exact lt_of_lt_of_le (by linarith only [ht,h x hx j hj,hq]) (Current.Multiple.norm_le_radius _)

theorem apart (hw : Carrier F u r X w) (hi : i ∈ nodes w) (hj : j ∈ nodes v) :
    Apart F.protect F.ratio.val i j := by
  obtain ⟨k,rfl⟩ := mem_nodes.mp hi
  obtain ⟨x,hx,he⟩ := hw.2.2 k
  exact h.center (q := ((w.2 k).center,⟨(w.2 k).last F.ratio.val,
    (w.2 k).last_pos F.ratio_ge⟩)) hx he hj

theorem differs (hf : Fit F) (hw : Carrier F u r X w) (hi : i ∈ nodes w) (hj : j ∈ nodes v) :
    (i,j) ∈ Differs := by
  left
  change j.center ≠ i.center
  intro he
  have ha := h.apart hw hi hj
  rw [Apart,he,Room.radial_zero] at ha
  exact (add_pos (mul_pos (of_fit hf).pos (i.last_pos F.ratio_ge))
    (mul_pos (of_fit hf).pos (j.last_pos F.ratio_ge))).not_ge ha.le

theorem disjoint (hf : Fit F) (hw : Carrier F u r X w) : Disjoint (nodes w) (nodes v) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  exact Network.Flow.Mark.Tree.free_irrefl hf.one F.ratio_ge _
    (Or.inl (h.apart hw hx hy))

theorem touches (hf : Fit F) (hq : ∃ x ∈ X, Passage.Kept F u r x q)
    (hj : j ∈ nodes v) : (q,j) ∉ Touches F.protect := by
  obtain ⟨x,hx,hk⟩ := hq
  intro hh
  exact (h.center hx hk hj).not_ge (hh.2.trans (by
    change F.protect * j.first + q.2.val ≤ _
    rw [add_comm]
    exact add_le_add (le_mul_of_one_le_left q.2.property.le hf.one)
      (mul_le_mul_of_nonneg_left (j.first_le F.ratio_ge) (of_fit hf).pos.le)))

end Remote

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component
end
