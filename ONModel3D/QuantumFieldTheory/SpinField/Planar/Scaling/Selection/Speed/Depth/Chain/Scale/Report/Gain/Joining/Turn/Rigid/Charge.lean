module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Covariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.OriginMap

/-! A signed test on a matched response remains covariant after restoring the mark factor on both diagrams. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid

open Finset Network Network.Flow
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3)
open Calibration.Symmetry
open Acceleration.Start
open Acceleration.Start.Transfer (Values amount)
open Acceleration.Support (Fiber Carrier)
open Shield.Frontier.Letter.Activation.Route.Trace.Component
open scoped Classical

variable {κ : Type} {F G : Frame κ} {T : Tuning κ}
    {X Y : Finset Site} {u r δ c : ℝ} {a : Wide}
    {w w' : Flow.Family} {R : Rigid} {γ : Group3}
    {J J' : Site → Values} {V V' : Values} {x : Item}
set_option maxHeartbeats 900000

theorem Covariant.charged (hv : Covariant (turning γ) G u r X Y V V')
    (hf : Fit G) (c : ℝ) :
    Covariant (turning γ) G u r X Y (fun q => Transfer.amount c q * V q)
      (fun q => Transfer.amount c q * V' q) := by
  refine ⟨?_,?_,?_⟩
  · intro p q hp hq he
    exact congrArg₂ (· * ·) (amount_eq hf hp.1 hq.1 he c) (hv.left _ _ hp hq he)
  · intro p q hp hq he
    exact congrArg₂ (· * ·) (amount_eq hf hp.1 hq.1 he c) (hv.right _ _ hp hq he)
  intro p q hp hq he
  rw [hv.read _ _ hp hq he,mul_left_comm]
  rw [turned_item] at he
  rw [amount_match hf hp.1 hq.1 he]

theorem paid_covariant (hf : Fit G) (hc : 1 ≤ c)
    {f : Table.Map (Site × Fiber G u r X)} {g : Table.Map (Site × Fiber G u r Y)}
    {i j : Site} (hv : Covariant (turning γ) G u r X Y (net c a f i) (net c a g j)) :
    Covariant (turning γ) G u r X Y (paid a f i) (paid a g j) := by
  have hn (q : Flow.Family) : Transfer.amount c q ≠ 0 := (pow_pos (one_pos.trans_le hc) _).ne'
  simpa only [net,mul_div_cancel₀ _ (hn _)] using hv.charged hf c

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
