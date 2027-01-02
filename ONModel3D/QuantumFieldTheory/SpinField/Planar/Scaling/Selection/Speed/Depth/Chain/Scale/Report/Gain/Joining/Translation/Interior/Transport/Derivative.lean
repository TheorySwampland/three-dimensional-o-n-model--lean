module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Collect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Power

/-! One letter acts by a continuous bilinear map. Differentiate it with both the letter and the remaining table moving along the real trial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

open Network Network.Flow Finset MeasureTheory
open Acceleration.Start.Transfer
open Acceleration.Support (Fiber Space)
open Letter.Period.Magnetic (N)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r : ℝ} {X V : Finset Site} {t : ℝ}
    {x : Site} {z : ℝ → Space F v r {x}} {z' : Space F v r {x}}
    {f : ℝ → Table.Map (Fiber F u r X)} {f' : Table.Map (Fiber F u r X)}
    {U : ℝ → ∀ i : ↥V, Space F v r {i.val}} {U' : ∀ i : ↥V, Space F v r {i.val}}
    {l : List ↥V}

set_option maxHeartbeats 1100000

theorem load_analytic (a χ : Wide) (hz : AnalyticAt ℝ z t) (hf : AnalyticAt ℝ f t) :
    AnalyticAt ℝ (fun s => loadLetter a χ (z s) (f s)) t := by
  let L := (N.pre (Shell.target F u r X x) (Shell.measurable_target ..)).comp
    (N.pre Prod.snd measurable_snd)
  let M := N.pre (fun p : Fiber F u r X => (a,p.val))
    (measurable_const.prodMk measurable_subtypeVal)
  have h := Flow.analytic_apply
    (((Band.attach F v r x false χ).analyticAt _).comp hz) ((L.analyticAt _).comp hf)
  exact (M.analyticAt _).comp h

theorem load_deriv (a χ : Wide) (hz : HasDerivAt z z' t) (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => loadLetter a χ (z s) (f s))
      (loadLetter a χ z' (f t) + loadLetter a χ (z t) f') t := by
  let L := (N.pre (Shell.target F u r X x) (Shell.measurable_target ..)).comp
    (N.pre Prod.snd measurable_snd)
  let M := N.pre (fun p : Fiber F u r X => (a,p.val))
    (measurable_const.prodMk measurable_subtypeVal)
  have h := M.hasFDerivAt.comp_hasDerivAt t
    (((Band.attach F v r x false χ).hasFDerivAt.comp_hasDerivAt t hz).clm_apply
      (L.hasFDerivAt.comp_hasDerivAt t hf))
  rw [map_add] at h
  exact h

theorem collect_analytic (a χ : Wide)
    (hU : ∀ i, AnalyticAt ℝ (fun s => U s i) t) (hf : AnalyticAt ℝ f t) (l : List ↥V) :
    AnalyticAt ℝ (fun s => collect a χ (U s) l (f s)) t := by
  induction l generalizing f with
  | nil => exact hf
  | cons i l ih => exact ih (load_analytic a χ (hU i) hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
