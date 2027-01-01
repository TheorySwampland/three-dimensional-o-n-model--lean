module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint.Room

/-! Omitting one isolated singleton makes the remaining graph a remote exterior in the omitted chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint

open Finset Filter Network Network.Flow Acceleration
open Acceleration.Support (Fiber Space)
open Acceleration.Register (Packet Isolated anchor)
open Acceleration.Cluster (Scheme site castMap)
open Shield.Final.Frozen (Row points)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Function (update_self update_of_ne)
open Slot (Mass)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u r H δ : ℝ} {a m n : ℕ}
    {X Y : Finset Site} {D S T : Finset (Finset Site)} {i : Site}
    (η : Wide) {f : Row F u r → ℝ}

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000

open Scaling.Selection.Letter.Period.Magnetic.Placement (stack translate)
open Scaling.Selection.Letter.Period.Magnetic.Initial.Place (Valid stack_mem)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Shield.Final.Frozen (returnAt at_anchor adapt rows)
open Mark.Tree (nodes mem_nodes)
open Turn.Draw (Choice choices mem_choices assemble)

variable (g : Scheme F u r H δ m a) (w : ∀ X, Fiber F u r X)
    (h : Packet H D) (hT : Packet H T) (c : Choice m H S T)

local notation "Id₀" => (ContinuousLinearMap.id ℝ (Mass F u))

open QFTInfra.Foundation (radius)
open Acceleration.Register (fine)
open Scaling.Selection.Letter.Period.Magnetic.Initial.Place (Invariant act Clear)
open Slot (scale)

open Scaling.Selection.Letter.Period.Magnetic.Initial.Place (remote)
open Mark (undo)

def outside (i : Site) (a m : ℕ) :=
  placed (Function.update w {i} (Support.unit F u r {i})) h a m

theorem unit_absent (X : Finset Site) (b : Item) :
    b ∉ nodes (piece a m H D (Support.unit F u r X)) := by
  rw [piece_eq]
  split <;> rw [mem_nodes] <;> rintro ⟨i,_⟩ <;> exact Fin.elim0 i

theorem outside_nodes (i : Site) (b : Item) :
    b ∈ nodes (outside w h i a m) ↔
      ∃ X ∈ D, X ≠ {i} ∧ b ∈ nodes (piece a m H D (w X)) := by
  rw [outside,placed_nodes]
  constructor
  · rintro ⟨X,hX,hb⟩
    by_cases he : X = {i}
    · subst X
      rw [update_self] at hb
      exact (unit_absent _ _ hb).elim
    exact ⟨X,hX,he,by rwa [update_of_ne he] at hb⟩
  rintro ⟨X,hX,he,hb⟩
  exact ⟨X,hX,by rwa [update_of_ne he]⟩

def exterior (i : Site) (a m : ℕ) :=
  Scaling.Selection.Letter.Period.Magnetic.Placement.place
    (undo (frame F r a m i)).1 (undo (frame F r a m i)).2 (outside w h i a m)

include g in
theorem exposed (hu : 1/3 ≤ u) (hi : Isolated m H D {i}) :
    Mark.Book.Remote F (exterior w h i a m) := by
  refine remote (q := frame F r a m i) (valid g _ h) (Slot.scale_lattice F a) (fun j => ?_)
  have hm := (outside_nodes (a := a) (m := m) w h i _).mp (mem_nodes.mpr ⟨j,rfl⟩)
  obtain ⟨X,hX,he,hb⟩ := hm
  exact cleared w hu hi hX he hb g h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint
end
