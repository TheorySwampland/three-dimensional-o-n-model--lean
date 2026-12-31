module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Unary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Lattice

/-! For a child of the actual lattice, the shift in
its parent chart is exactly the displacement used to
construct the low inverse. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster

open Filter
open scoped Topology


open scoped Classical
open Finset
variable {s d : ℕ} {q C L ε : ℝ}

open Network Network.Flow
open Network.Flow.Slot (Mass Local scale)
open Letter.Period.Magnetic (N)
open Support (Space Fiber)
open Acceleration.Bundle (Pair Activity)
open Register (Packet Geometry Isolated anchor output size width_real)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
variable {κ : Type} {F : Frame κ} {u r H δ : ℝ}
    {a m : ℕ} {X Y : Finset Site} {D : Finset (Finset Site)}

variable (g : Scheme F u r H δ m a) (η : Wide) (h : Packet H D)

open Register (fiber mem_fiber constant)
local notation "Input" => ℝ × Pair F u r

open Letter.Period.Magnetic.Packing (Grid)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Register (fine)
open Lag (Cut Collar)
variable {γ : ℝ} {y x : Site} {w : Collar F u r (r*δ/10) a}

theorem fine_child (m : ℕ) (r : ℝ) (y : Site) (i : Grid m) :
    fine m r (width m • y + i.val) - r • embed y = Shift.position r i := by
  rw [← Register.fine_block m r y]
  simp only [Register.fine,Stress.Fixed.Construction.Mesh.Root.Block.center,zero_add,
    map_add,smul_add,add_sub_cancel_left]
  exact smul_comm _ _ _

theorem alone (m : ℕ) (H : ℝ) (x : Site) : Isolated m H {{x}} {x} := by
  refine ⟨card_singleton _,?_⟩
  intro Y hY hne
  exact (hne (mem_singleton.mp hY).symm).elim

theorem site_singleton (h : Packet H {{x}}) (i : Fin ({{x}} : Finset (Finset Site)).card) :
    site h i = {x} := mem_singleton.mp (h.enumerate i).property

theorem term_child (hr : Slot.Room F u η γ) (w : Collar F u r (r*δ/10) a)
    (i : Grid m) (q : ℝ) (z : Input)
    (hx : x = width m • y + i.val)
    (h : Packet H {{x}}) (hy : output m {{x}} = {y}) :
    Bundle.home y (term g η h q hy (card_singleton {x}) (fun _ => z)) =
      w.move hr i (z.2.2 x) := by
  rw [atParent_term,merge_apply]
  refine unary η (layout g h) g.room hr (w.cut i) (card_singleton {x}) hy ?_ ?_ ?_
    (z.2.2 x) _ ?_
  · intro j
    rw [site_singleton,Register.source,ite_eq_left (alone ..)]
  · intro j
    change Register.origin m H r {{x}} (site h j) - r • embed y = Shift.position r i
    rw [site_singleton,Register.origin,ite_eq_left (alone ..),Register.anchor_singleton,hx,fine_child]
  · intro j
    change Register.zoom F a m H {{x}} (site h j) = _
    rw [site_singleton,Register.zoom,ite_eq_left (alone ..)]
  intro j
  dsimp only
  rw [site_singleton]
  have he := isolated_eval q z.2 (alone m H x)
  rw [Register.anchor_singleton] at he
  exact he


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster
end
