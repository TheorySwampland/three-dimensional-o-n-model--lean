module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Render
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board.Neutral

/-! A neutral lattice product combines the disjoint lists of physical slots of its constituent diagrams. -/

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

variable {k : ℕ} {P : Fin k → Finset Site} {L : Layout F w w r r P X}
    {g η} {R : Fin k → Finset Port}
    {z : ∀ i, Input F u (r*(1/2+δ)) r B → Space F w r (P i)}

theorem neutral (hL : Board.Neutral L) (hw : w < 1/2)
    (hz : ∀ i, Rendered g η f (R i) (z i))
    (hd : ∀ i j, i ≠ j → Disjoint (R i) (R j)) :
    Rendered g η f (univ.biUnion R)
      (fun x => L.product η g.protect hw (fun i => z i x)) := by
  refine ⟨stack (L.product η g.protect hw) (fun _ => Turn.tested_slot _ _ _ _)
    (fun i => (hz i).uses) hd,fun x => ?_⟩
  choose y hy hn using fun i => (hz i).points x
  refine ⟨L.assemble y,?_,?_⟩
  · rw [funext hy,L.product_point]
  ext e
  rw [hL.contains,trace,mem_image]
  constructor
  · rintro ⟨i,hi⟩
    rw [hn,trace] at hi
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hi
    obtain ⟨j,hj,hd⟩ := mem_biUnion.mp hd
    exact ⟨d,mem_biUnion.mpr ⟨j,mem_biUnion.mpr ⟨i,mem_univ _,hj⟩,hd⟩,rfl⟩
  rintro ⟨d,hu,rfl⟩
  obtain ⟨j,hj,hd'⟩ := mem_biUnion.mp hu
  obtain ⟨i,_,hj'⟩ := mem_biUnion.mp hj
  refine ⟨i,?_⟩
  rw [hn,trace]
  exact mem_image_of_mem _ (mem_biUnion.mpr ⟨j,hj',hd'⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action
end
