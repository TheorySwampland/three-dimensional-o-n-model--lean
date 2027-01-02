module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Transport.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Transport.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Coefficient

/-! Projecting the labelled series onto a fixed observation commutes with every Taylor coefficient. The unused list has the same order at each index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

open Finset Network Network.Flow MeasureTheory
open Acceleration.Support (Fiber Space)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Occupancy.Entry (matchesPin)
open scoped Classical

variable {κ Z : Type} {F : Frame κ} {u v r : ℝ} {X V : Finset Site}
    (p : ↥V → Z) (a χ : Wide)

local notation "Front" => Label.State (Subtype fun i => i ∈ V) Z F u r X

set_option maxHeartbeats 800000

open Shield.Frontier.Letter.Activation.Record
open Filter
open scoped Topology

variable {U : ℝ → ∀ i : ↥V, Space F v r {i.val}} {f : ℝ → Table.Map (Fiber F u r X)}
    (hU : ∀ i, AnalyticAt ℝ (fun s => U s i) 0) (hf : AnalyticAt ℝ f 0)

local notation "bundle₀" => fun t => dressed p a χ (U t) (f t)

include hU hf

theorem dressed_analytic : AnalyticAt ℝ bundle₀ 0 := by
  unfold dressed
  refine Finset.analyticAt_fun_sum _ fun J _ => ?_
  exact ((Occupancy.Entry.mask J).analyticAt _).comp
    (((pinGate p).analyticAt _).comp (collect_analytic a χ hU hf (pending J)))

theorem dressed_slice (l : Label ↥V Z) (m : ℕ) :
    Patch.slice l (Arc.coeff 0 bundle₀ m) =
      if matchesPin p l then
        Arc.coeff 0 (fun t => collect a χ (U t) (pending l.seen) (f t)) m
      else 0 := by
  let L := N.pre (Prod.mk l) (measurable_const.prodMk measurable_id)
    (Λ := Front)
  have h := (Arc.expands (dressed_analytic p a χ hU hf)).map L
  by_cases hl : matchesPin p l
  · rw [ite_eq_left hl]
    refine congrFun (h.unique (Arc.expands (collect_analytic a χ hU hf (pending l.seen))) ?_) m
    exact Eventually.of_forall fun t => (presented p a χ (U (0+t)) (f (0+t)) l).trans
      (ite_eq_left hl)
  rw [ite_eq_right hl]
  have hz : Residue.Expands (fun _ : ℝ => (0 : Table.Map (Fiber F u r X))) (fun _ => 0) :=
    Eventually.of_forall fun _ => by
      simpa only [smul_zero] using
        (show HasSum (fun _ : ℕ => 0) (0 : Table.Map (Fiber F u r X)) from hasSum_zero)
  refine congrFun (h.unique hz ?_) m
  exact Eventually.of_forall fun t => (presented p a χ (U (0+t)) (f (0+t)) l).trans
    (ite_eq_right hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
