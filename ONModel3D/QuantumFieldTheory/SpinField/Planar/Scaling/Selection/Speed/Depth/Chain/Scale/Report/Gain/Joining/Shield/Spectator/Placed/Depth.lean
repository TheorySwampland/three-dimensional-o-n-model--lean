module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Keeps

/-! Test nested layouts under the same ambient condition at every depth. A common outside set suffices for both flattening and replacement. -/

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

variable {R : Mass F v →L[ℝ] ℝ} {hu : u < 1/2}
variable {hA hv θ o}

theorem Keeps.replace (h : Keeps hA hv θ o D R)
    (hi : Invariant F (Flow.value F.cost F.period_pos o θ.width))
    (hl : Avoid L D)
    {X Y : Fin n → Mass F u} (hr : ∀ i, Visit.Same θ o hA hu (X i) (Y i)) :
    R (L.product θ hA hu X) = R (L.product θ hA hu Y) :=
  h _ _ fun w hw => (hl.far ⟨w.property.1,w.property.2.1⟩ hw).replace hi hr

theorem Keeps.flatten (h : Keeps hA hv θ o D R)
    (hi : Invariant F (Flow.value F.cost F.period_pos o θ.width))
    (hl : Avoid L D) (H : Layout F q u k) (hq : q < 1/2) (x : Fin (n*k) → Mass F q) :
    R (L.product θ hA hu (fun i => H.product θ hA hq (fun j => x (finProdFinEquiv (i,j))))) =
    R ((Visit.together L H).product θ hA hq x) :=
  h _ _ fun w hw => (hl.far ⟨w.property.1,w.property.2.1⟩ hw).flatten H hi hq x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed
end
