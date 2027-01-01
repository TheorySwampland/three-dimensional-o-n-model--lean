module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frozen.Output

/-! The output point in one marked cluster has exactly the nodes of the placed fine inputs. -/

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
open Shield.Final.Frozen (returnAt at_anchor adapt)
open Mark.Tree (nodes mem_nodes)
open Turn.Draw (Choice choices mem_choices assemble)

variable (g : Scheme F u r H δ m a) (w : ∀ X, Fiber F u r X)
    (h : Packet H D) (hT : Packet H T) (c : Choice m H S T)

local notation "Id₀" => (ContinuousLinearMap.id ℝ (Mass F u))

theorem stack_sites (z : Finset Site → Flow.Family) (b : Item) :
    b ∈ nodes (stack (fun i => z (site h i))) ↔ ∃ X ∈ D, b ∈ nodes (z X) := by
  rw [stack_mem]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨site h i,(h.enumerate i).property,hi⟩
  rintro ⟨X,hX,hb⟩
  obtain ⟨i,hi⟩ := h.enumerate.surjective ⟨X,hX⟩
  exact ⟨i,by rwa [site,hi]⟩

theorem cluster (p : Turn.Draw.Mark D) :
    ∃ y : Fiber F u r (Turn.Draw.output m p),
      Shield.Final.Frozen.product g η Id₀ h p (points η w) = Support.point η y ∧
      ∀ b, b ∈ nodes y.val ↔ ∃ X ∈ D, b ∈ nodes (piece a m H D (w X)) := by
  let L := Turn.Draw.placement g h p
  let t := fun i => input m H D (w (site h i))
  let V := L.assemble t
  let y : Fiber F u r (Turn.Draw.output m p) :=
    ⟨V.val,V.property.enlarge g.room Subset.rfl⟩
  refine ⟨y,?_,fun b => stack_sites h (fun X => piece a m H D (w X)) b⟩
  have he : (fun i => adapt Id₀ r m H D (site h i) (points η w (site h i))) =
      fun i => Support.point η (t i) := funext fun _ => input_point η _ _ _ _
  rw [Shield.Final.Frozen.product,he,Support.Layout.product_point,Bundle.extend,Start.includeCell_point]

theorem selected (p : ↥(choices m H S X)) :
    ∃ y : Fiber F u r X,
      Shield.Final.Frozen.contribution g η Id₀ p (points η w) = Support.point η y ∧
      ∀ b, b ∈ nodes y.val ↔ ∃ Z ∈ p.val.1, b ∈ nodes (piece a m H p.val.1 (w Z)) := by
  obtain ⟨_,hp,he⟩ := mem_choices.mp p.property
  obtain ⟨y,hy,hm⟩ := cluster η g w hp.1 p.val.2
  refine ⟨relabel he y,?_,hm⟩
  rw [Shield.Final.Frozen.contribution,hy,relabel_point]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint
end
