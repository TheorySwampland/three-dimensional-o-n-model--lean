module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Spacing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Tensor

/-! Order the untouched positions once. The empty word and every partially activated word use the same product convention. -/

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

abbrev Frozen (G : Frame κ) (v r : ℝ) (V : Finset Site) :=
  ∀ i : Fin V.card, Fiber G v r {(V.equivFin.symm i).val}

def frozen (x : ∀ i : ↥V, Space G v r {i.val}) : N (Frozen G v r V) :=
  tensor (fun i : Fin V.card => unit G v r {(V.equivFin.symm i).val})
    (fun i => x (V.equivFin.symm i))

def join (w : Flow.Family) (y : Frozen G v r V) :=
  Flow.join w (stack fun i => (y i).val)

theorem join_nodes (w : Flow.Family) (y : Frozen G v r V) :
    nodes (join w y) = nodes w ∪ univ.biUnion (fun i => nodes (y i).val) := by
  rw [join,nodes_join]
  refine congrArg (nodes w ∪ ·) ?_
  ext z
  simp only [stack_mem,mem_biUnion,mem_univ,true_and]

theorem join_measurable :
    Measurable (fun z : Flow.Family × Frozen G v r V => join z.1 z.2) :=
  measurable_join.comp (measurable_fst.prodMk ((measurable_stack _).comp
    (measurable_pi_iff.mpr fun i => measurable_subtypeVal.comp
      ((measurable_pi_apply i).comp measurable_snd))))

def frozenPrice (χ : Wide) (y : Frozen G v r V) :=
  ∏ i, Slot.price G χ.val (y i).val

theorem frozenPrice_pos (χ : Wide) (y : Frozen G v r V) : 0 < frozenPrice χ y :=
  prod_pos fun _ _ => Slot.price_pos ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end
