module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint.Scatter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack.Real

/-! For every admissible choice, the nested product has the same nodes as the single product of all placed fine inputs. -/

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

def placed (a m : ℕ) :=
  stack (fun i => piece a m H D (w (site h i)))

theorem placed_nodes (a m : ℕ) (b : Item) :
    b ∈ nodes (placed w h a m) ↔ ∃ X ∈ D, b ∈ nodes (piece a m H D (w X)) :=
  stack_sites h (fun X => piece a m H D (w X)) b

include g in
theorem valid : Valid F (placed w h a m) := by
  let z := fun i => input m H D (w (site h i))
  exact ⟨((Cluster.layout g h).assemble z).property.1,((Cluster.layout g h).assemble z).property.2.1⟩

theorem collect :
    ∃ y : ∀ X, Fiber F u r X,
      (∀ X ∈ T, rows g η Id₀ c (points η w) X = points η y X) ∧
      nodes (Stack.combined hT y) =
        nodes (placed w (Shield.Final.Fair.packet g.geometry hT c) a m) := by
  choose z hz hm using fun j : ↥T => selected η g w (c j)
  let y := fun X => if h : X ∈ T then z ⟨X,h⟩ else Support.unit F u r X
  have he (j : ↥T) : y j.val = z j := dite_eq_left j.property
  refine ⟨y,fun X hX => ?_,?_⟩
  · rw [Shield.Final.Frozen.rows,dite_eq_left hX,hz,points,show y X = z ⟨X,hX⟩ from he ⟨X,hX⟩]
  ext b
  rw [placed_nodes]
  change b ∈ nodes (stack (fun j => (y (site hT j)).val)) ↔ _
  rw [stack_sites hT (fun X => (y X).val)]
  constructor
  · rintro ⟨X,hX,hb⟩
    let j : ↥T := ⟨X,hX⟩
    rw [show y X = z j from he j,hm] at hb
    obtain ⟨Z,hZ,hb⟩ := hb
    refine ⟨Z,Turn.Draw.mem_assemble.mpr ⟨j,hZ⟩,?_⟩
    rw [piece_same (isolated c j hZ g.geometry hT)]
    exact hb
  rintro ⟨X,hX,hb⟩
  obtain ⟨j,hj⟩ := Turn.Draw.mem_assemble.mp hX
  refine ⟨j.val,j.property,?_⟩
  rw [he,hm]
  rw [piece_same (isolated c j hj g.geometry hT)] at hb
  exact ⟨X,hj,hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint
end
