module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Intrinsic.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Factor

/-! On two fully funded chains the equality at each length survives the exact geometric weighting of the physical series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Intrinsic

open Network Network.Flow Finset MeasureTheory
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Network.Flow.Room (Proper Buffered Ample)
open Acceleration.Start
open Acceleration.Start.Transfer (Values)
open Diamond (Gate Branch Adjacent)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {w z : Flow.Family} {i j : Item} {n m : ℕ} {g h : Gate F q}
    {W : Values}
open QFTInfra.Foundation (Point)
open Room (Avoids)
variable {o : F.Tables}
set_option maxHeartbeats 950000

open Flow.Joint.Density (Funded weighted weighted_form)

theorem tally {P : Type} [MeasurableSpace P]
    {S : F.Quantity o (P × ℕ)} {c : Weight P} {G : F.Quantity o ℕ}
    {hG : G.weight = Weight.one} {a b : P}
    (ha : Funded S c a) (hb : Funded S c b)
    (hr : ∀ n, S.form W (a,n) = S.form W (b,n)) :
    (F.tally S c G hG).form W a = (F.tally S c G hG).form W b := by
  change (∫ n : ℕ, (1/2:ℝ)^n * (weighted S c G hG).form W (a,n) ∂Measure.count) =
    ∫ n : ℕ, (1/2:ℝ)^n * (weighted S c G hG).form W (b,n) ∂Measure.count
  refine integral_congr_ae (.of_forall fun n => ?_)
  dsimp only
  rw [weighted_form S c G hG ha,weighted_form S c G hG hb,hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Intrinsic
end
