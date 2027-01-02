module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Rise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Source

/-! For each chosen marked component, keep the true occupied sites and only the ordinary child positions its own channel can use. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action

open Finset Network Network.Flow Acceleration
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Function (update update_self update_of_ne update_eq_self)
open Calibration
open Support (Space Fiber Layout)
open Register (Packet lattice)
open Board (RoomFor)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u v r w s H δ : ℝ} {B U X Y Z : Finset Site}
    {D : Finset (Finset Site)} {m n : ℕ} (g : Cluster.Scheme F u r H δ m n)
    (l : Parent.Length F u r δ) (η : Wide)

local notation "v₀" => r*(1/2+δ)
set_option maxHeartbeats 1100000
open Mark.Tree (nodes mem_nodes nodes_join)
open Letter.Period.Magnetic
open Stress.Fixed.Construction.Mesh.Root (embed)
open Exterior (Reading Separation)
open Initial.Place (Invariant act)
variable {S R : Finset Port} {f : Item → Item}
    {a : Input F u (r*(1/2+δ)) r B → Space F w r X}
    {b : Input F u (r*(1/2+δ)) r B → Space F s r Y}
open Stress.Fixed.Construction.Mesh.Root
open Letter.Period.Magnetic.Report (tile)
open Rebase (Inside)
open Turn
open Raise (Covered)
open Board (available vacant)

variable (hp : Packet H D) (hd : Disjoint (Register.support D) Z)

def used (D : Finset (Finset Site)) (Z : Finset Site) :=
  D.image Port.group ∪ Z.image Port.letter

def record (x : Input F u (r*(1/2+δ)) r B) :=
  Raise.attach g η l.edge hd (N.product (active g η hp x) (idle g l η Z x))

theorem render_record :
    Rendered g η id (used D Z) (record g l η hp hd (B := B)) := by
  have ha := render_active g η (B := B) hp
  have hb := render_idle g l η (B := B) Z
  have he : Disjoint (D.image Port.group) (Z.image Port.letter) :=
    Disjoint.mono_left subset_union_right disjoint_letters
  refine ⟨(ha.uses.product hb.uses he).move _ (fun _ => Parent.tested_attach g η l.edge hd),
    fun x => ?_⟩
  obtain ⟨p,ha,hp'⟩ := ha.points x
  obtain ⟨q,hb,hq'⟩ := hb.points x
  refine ⟨Raise.mix g l.edge hd (p,q),?_,?_⟩
  · rw [record,ha,hb,Parent.attach_point]
  change nodes (Flow.join p.val q.val) = _
  rw [nodes_join,hp',hq',used,trace,trace,trace,union_biUnion,image_union]

variable (hy : Fits m u r δ Y D) (hz : Covered m Y Z)

def component (x : Input F u (r*(1/2+δ)) r B) :=
  squeeze g η hy hz (record g l η hp hd x)

theorem render_component :
    Rendered g η (moved F m) (used D Z) (component g l η hp hd hy hz (B := B)) :=
  (render_record g l η hp hd).rise (Rebase.fits g hy hz)

open Roster (Words pull)

variable {C : Type} (hB : B ⊆ U)
    (old : Words C B → Space F (r*(1/2+δ)) r B)
    (d : Parent.Entries C F (r*(1/2+δ)) r) (W : C → Slot.Mass F u) (x : Words C U)
    (pad : C) (hZ : Register.support D ∪ Z ⊆ U)

theorem record_data :
    record g l η hp hd (data hB old d W x pad) =
    Raise.attach g η l.edge hd
      (N.product (Raise.active g η hp d (Roster.record hp (Roster.pull hZ x)).1)
        (Raise.idle g η l.small l.lattice W Z (Roster.record hp (Roster.pull hZ x)).2)) := by
  have ha : active g η hp (data hB old d W x pad) =
      Raise.active g η hp d (Roster.record hp (Roster.pull hZ x)).1 := by
    refine congrArg ((Raise.occupied g hp).product η g.protect (g.room.trans_lt g.small))
      (funext fun i => ?_)
    refine congrArg (d _) (funext fun z => ?_)
    exact dite_eq_left (hZ (mem_union_left _ (Register.subset_support (hp.enumerate i).property z.property)))
  have hb : idle g l η Z (data hB old d W x pad) =
      Raise.idle g η l.small l.lattice W Z (Roster.record hp (Roster.pull hZ x)).2 := by
    refine congrArg ((Raise.ordinary g l.small l.lattice _).product η g.protect g.small)
      (funext fun i => ?_)
    refine congrArg (Support.toSingle r) (congrArg W ?_)
    exact dite_eq_left (hZ (mem_union_right _ (Z.equivFin.symm i).property))
  rw [record,ha,hb]

theorem component_data :
    component g l η hp hd hy hz (data hB old d W x pad) =
    raw g η hp l.edge hd l.small l.lattice hy hz d W (Roster.record hp (Roster.pull hZ x)) := by
  rw [component,record_data g l η hp hd hB old d W x pad hZ]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action
end
