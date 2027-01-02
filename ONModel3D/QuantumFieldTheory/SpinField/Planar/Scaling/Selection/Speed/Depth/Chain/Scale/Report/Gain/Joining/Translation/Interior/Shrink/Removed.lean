module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Shrink.Rest

/-! Reading an ordered tuple is independent of the order change after an initial assignment or after moving a designated site into the active graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial

open Finset Network Network.Flow MeasureTheory
open Acceleration.Support (Fiber Space Carrier unit tensor joined stacked)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (stack measurable_stack)
open Letter.Period.Magnetic.Initial.Place (stack_mem)
open Network.Flow.Mark.Tree (nodes nodes_join)
open Stress.Fixed.Construction.Mesh.Root (embed)
open scoped Classical Topology

variable {κ : Type} {G : Frame κ} {u v r : ℝ} {V Y X : Finset Site}
    {w : Flow.Family} {χ : Wide}

set_option maxHeartbeats 800000

open Function (update_self update_of_ne)
open Acceleration.Support (point)
open Letter.Period.Magnetic.Initial (Tested)

variable {J : Finset ↥V}
    {x : ∀ i : ↥V, Space G v r {i.val}}

local notation "V₀" => unassigned V J

theorem order_nodes (w : Flow.Family) (z : ∀ i : ↥V, Fiber G v r {i.val}) (b : Item) :
    b ∈ nodes (join w (frozenOrder z)) ↔ b ∈ nodes w ∨ ∃ i, b ∈ nodes (z i).val := by
  rw [join,nodes_join,mem_union,stack_mem]
  exact or_congr Iff.rfl
    ⟨fun ⟨i,h⟩ => ⟨V.equivFin.symm i,h⟩,by
      rintro ⟨i,h⟩
      obtain ⟨k,rfl⟩ := V.equivFin.symm.surjective i
      exact ⟨k,h⟩⟩

theorem initial_nodes (w : Flow.Family) (z : ∀ i : ↥V, Fiber G v r {i.val}) :
    nodes (join w (frozenOrder z)) = nodes (join w (frozenOrder (rest ∅ z))) := by
  ext b
  simp only [order_nodes w z,rest_nodes,notMem_empty,not_false_eq_true,true_and]

theorem erase_nodes (w : Flow.Family) (z : ∀ i : ↥V, Fiber G v r {i.val}) (i : ↥V) :
    nodes (join w (frozenOrder z)) =
      nodes (join (Flow.join w (z i).val) (frozenOrder (rest {i} z))) := by
  ext b
  rw [order_nodes,rest_nodes,nodes_join,mem_union,or_assoc]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨j,hj⟩
    by_cases h : j = i
    · exact .inl (h ▸ hj)
    exact .inr ⟨j,by simpa only [mem_singleton] using h,hj⟩
  exact fun h => h.elim (fun h => ⟨i,h⟩) (fun ⟨j,_,hj⟩ => ⟨j,hj⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end
