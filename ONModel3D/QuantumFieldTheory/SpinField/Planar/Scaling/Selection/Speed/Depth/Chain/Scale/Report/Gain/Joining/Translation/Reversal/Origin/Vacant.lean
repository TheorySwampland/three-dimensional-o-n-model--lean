module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Ambient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Source

/-! The empty packet contributes a unit. A single active block contributes one unaltered input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin

open Finset Network Network.Flow Acceleration Calibration
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Support (Space Fiber)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed
open Direct.Stack (Same Symmetric)
open Mark.Tree (nodes nodes_join)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u v w r : ℝ} {X Y Z : Finset Site} {η : Wide}

open Precision.Circuit
open Precision.Circuit.Action (Atom Port Uses Input Rendered)
open Register (lattice)
open Translation.Packet (packets mem_packets)

variable {H δ : ℝ} {m n : ℕ} {B : Finset Site} {D : Finset (Finset Site)}
    (g : Cluster.Scheme F u r H δ m n) (η : Wide)

local notation "v₀" => r*(1/2+δ)
set_option maxHeartbeats 1100000

theorem node_unit (F : Frame κ) (u r : ℝ) (X : Finset Site) :
    nodes (Support.unit F u r X).val = ∅ := by
  ext z
  refine iff_of_false ?_ (notMem_empty z)
  intro hz
  obtain ⟨j,_⟩ := Mark.Tree.mem_nodes.mp hz
  exact Fin.elim0 j

theorem render_unit :
    Rendered g η id ∅ (fun _ : Input F u (v₀) r B =>
      Support.point η (Support.unit F (v₀) r X)) := by
  refine ⟨Uses.fixed _,fun x => ⟨_,rfl,?_⟩⟩
  rw [node_unit,Action.trace,image_id,biUnion_empty]

theorem render_group (X : Finset Site) :
    Rendered g η id {Port.group X}
      (fun z : Input F u (v₀) r B => z (.group X)) := by
  refine ⟨Uses.slot (P := Atom F u (v₀) r B) (Port.group X),fun x => ⟨x (.group X),rfl,?_⟩⟩
  rw [Action.trace,singleton_biUnion,image_id]
  rfl

theorem support_add (Z : Finset Site) (D : Finset (Finset Site)) :
    Register.support (insert Z D) = Z ∪ Register.support D := by
  ext z
  rw [Register.mem_support,mem_union,Register.mem_support]
  simp only [mem_insert]
  constructor
  · rintro ⟨y,hy|hy,hz⟩
    · exact .inl (hy ▸ hz)
    exact .inr ⟨y,hy,hz⟩
  rintro (hz|⟨y,hy,hz⟩)
  · exact ⟨Z,Or.inl rfl,hz⟩
  exact ⟨y,Or.inr hy,hz⟩

theorem apart_add (hZ : Z ∉ D) (hd : Register.Packet H (insert Z D)) :
    (lattice H).Apart Z (Register.support D) := by
  have hz := mem_insert_self Z D
  refine (Register.apart_iff (hd.nonneg hz)).mpr fun x hx y hy => ?_
  obtain ⟨Y,hY,hy⟩ := Register.mem_support.mp hy
  exact hd.apart Z hz Y (mem_insert_of_mem hY) (fun he => hZ (he ▸ hY)) x hx y hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
