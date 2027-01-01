module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe.Ordinary

/-! Integrate one ordinary spectator block against every unmarked assembly on the free slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed

open Network Network.Flow Finset
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Initial (Separate Tested)
open Letter.Period.Magnetic.Recovery (Exterior Outside)
open Letter.Period.Magnetic.Initial.Place (Invariant mixed Valid)
open Letter.Period.Magnetic.Recovery.Seed (separate_eq product_normal)
open Letter.Period.Magnetic.Recovery.Full (socket socket_nodes)
open Mark.Tree (nodes nodes_join mem_nodes)
open Network.Flow.Slot (Mass Local)
open Precision
open scoped Classical

variable {κ : Type} {F : Frame κ} {q u v : ℝ} {n k : ℕ}
    {L : Layout F u v n} {H : Layout F q u k}
    {D : Set Item} {W : Flow.Family}

open Slot (price price_pos)
open Letter.Period.Magnetic.Initial (swap Good Polynomial Admissible)
open Letter.Period.Magnetic.Initial.Window (integrate encoded)
open QFTInfra.Foundation (Config)
variable (hA : 1 ≤ F.protect) (hv : v < 1/2) (θ : Wide) (o : F.Tables)

variable {d r : ℝ}
    (g : Letter.Period.Magnetic.Initial.Layout F v r)
    (p : Polynomial r) {K : Critical.Interaction.Kernel 2}

theorem join_ordinary (ho : Probe.Ordinary θ o K d) (x : Config 2 p.n)
    (hx : Good r x) (w : Slot.Local F v)
    (hv' : Valid F (Flow.join (g.diagram p.color x).val w.val))
    (hw : Plain w.val) :
    Visit.test θ o g.protect hv (g.diagram p.color x).val (Slot.point θ w) =
      (∏ i, (g.unitAt x i).val^d) *
        Mobius.Table.value K (encoded d w.val * Mobius.Table.monic p.color x) := by
  have hp : Plain (g.diagram p.color x).val := by rw [g.diagram_val _ hx]; exact fun _ => rfl
  rw [Visit.test,Slot.pairing_point,F.put_slice,ho _ hv' (hp.join hw)]
  rw [g.diagram_val _ hx,encoded,Mark.word_join,map_mul]
  change Mobius.Table.value K (encoded d (g.family p.color x) * encoded d w.val) = _
  rw [Probe.encode,mul_comm, mul_smul_comm,map_smul,smul_eq_mul]

theorem emits (ho : Probe.Ordinary θ o K d)
    (hw : Letter.Period.Magnetic.Initial.Admissible F θ d) (hs : In g p D) :
    Emits θ (outer hA hv θ o (p.mass g hw)) D d K
      (Letter.Period.Magnetic.Initial.Window.block p) := by
  intro u n L hL x hx
  rw [outer_eq]
  refine Probe.evaluate θ g p hw _ _ fun y hy hn => ?_
  rw [atom]
  have hh := (g.diagram p.color y).property
  exact join_ordinary hv θ o g p ho y hy _
    ((hL.far ⟨hh.1,hh.2.1⟩ (hs y hy hn)).join x) hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed
end
