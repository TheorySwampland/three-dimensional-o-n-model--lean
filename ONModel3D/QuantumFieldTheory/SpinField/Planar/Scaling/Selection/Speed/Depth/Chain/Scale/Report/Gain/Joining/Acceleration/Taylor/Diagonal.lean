module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Multi.Gather

/-! Sum the insertion degrees and then evaluate in the moving
center. Both operations use the same analytic domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor

open Filter
open scoped Topology

open scoped NNReal ENNReal
open Finset Function

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

open Acceleration.Bundle (Sheet get repeatAlong)
open Letter.Period.Magnetic.Recovery.Local
variable {t C : ℝ} {n k : ℕ}

variable {ι : Type} {speed : ℝ} [CompleteSpace F]
set_option maxHeartbeats 650000


theorem diagonal (f : ι → ℝ → Multi.Series E F)
    (P : ℕ → ι → Multi.Series E F) (hC : 0 < C)
    (hP : ∀ r i n, ‖(P r i).terms n‖ ≤ C^n)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), ‖speed*t‖ < 1 ∧ ∀ i n (x : E) (u : Sheet ℕ F),
      (∀ k, u k = (P k i).terms n (fun _ => (t,x))) →
      evaluate F (speed*t) u = (f i t).terms n (fun _ => (t,x))) :
    Nonempty (Scalar.Cover (fun i t => (f i t).run t)) := by
  let S := fun k => Multi.Series.gather (P k) hC (hP k)
  have hS (k n : ℕ) : ‖(S k).terms n‖ ≤ C^n := Bundle.collect_bound (F := fun _ : ι => F) hC.le (fun i => (P k i).terms) (hP k) n
  let R := Multi.Series.gather S hC hS
  let g := Function.uncurry R.run
  refine cover (analytic_apply g R.expansion.analyticAt speed) ?_
  have hf : Tendsto (fun y : ℝ × E => y.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto 0
  filter_upwards [R.expansion.eventually_hasSum,hf.eventually he] with y hy hh i
  rw [zero_add] at hy
  let pi := get (fun _ : ι => F) i
  have hs := (hy.mapL (evaluate (Sheet ι F) (speed*y.1))).mapL pi
  refine HasSum.tsum_eq ?_ |>.symm
  refine hs.congr_fun fun n => ?_
  let x := R.terms n (fun _ => y)
  have hu := (sum_eval hh.1 x).mapL pi
  have hv := sum_eval hh.1 (repeatAlong id pi x)
  have hw : pi (evaluate (Sheet ι F) (speed*y.1) x) = evaluate F (speed*y.1) (repeatAlong id pi x) :=
    hu.unique (hv.congr_fun fun k => map_smul pi _ _)
  exact (hw.trans (hh.2 i n y.2 _ fun k => rfl)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor
end
