module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Transport.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Kernel

/-! A whole list of moving letters is analytic as a continuous operator of the terminal reading. Its Taylor coefficients can therefore be applied to the true bare defect. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

open Network Network.Flow Finset MeasureTheory Filter
open Acceleration.Start.Transfer
open Acceleration.Support (Fiber Space)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Shield.Frontier.Letter.Activation.Record
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u v r : ℝ} {X V : Finset Site}
    {a β χ : Wide} {z : Site}

local notation "Obs" => Table.Map (Fiber F u r X)
set_option maxHeartbeats 1100000

theorem load_operator (a χ : Wide) {m : ℝ → Space F v r {z}} (hm : AnalyticAt ℝ m 0) :
    AnalyticAt ℝ (fun t => loadLetter (X := X) (u := u) a χ (m t)) 0 := by
  unfold loadLetter
  exact Slot.analytic_comp analyticAt_const (Slot.analytic_comp
    (((Band.attach F v r z false χ).analyticAt _).comp hm) analyticAt_const)

variable {U : ℝ → ∀ i : ↥V, Space F v r {i.val}}
    (hU : ∀ i, AnalyticAt ℝ (fun t => U t i) 0)

include hU

theorem collect_operator (a χ : Wide) (l : List ↥V) :
    AnalyticAt ℝ (fun t => collect (X := X) (u := u) a χ (U t) l) 0 := by
  induction l with
  | nil => exact analyticAt_const
  | cons i l ih => exact Slot.analytic_comp ih (load_operator a χ (hU i))

theorem collect_coeff (a χ : Wide) (l : List ↥V) {f : ℝ → Obs}
    (hf : AnalyticAt ℝ f 0) (n : ℕ) :
    Arc.coeff 0 (fun t => collect a χ (U t) l (f t)) n =
      ∑ j ∈ range (n+1),
        Arc.coeff 0 (fun t => collect (X := X) (u := u) a χ (U t) l) j
          (Arc.coeff 0 f (n-j)) := by
  have hc := collect_operator (X := X) (u := u) hU a χ l
  exact congrFun ((Arc.expands (collect_analytic a χ hU hf l)).unique
    ((Arc.expands hc).apply (Arc.expands hf)) .rfl) n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
