module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Empty
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube.Box.Law
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The angular entropy on growing free cubes

Truncate to a common finite number of digits before invoking the
free-volume limit. Both tails are controlled by the same quota. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane

open Filter MeasureTheory
open scoped Topology
open UniqueCFT.Entropy
open StatisticalMechanics
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem empty_limit (hν : IsFreeBoundaryState betaChi ν) (A : Finset Sweep.Site) :
    Tendsto (fun n => record n ∅ A) atTop (𝓝 (entropy ν A)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : 0 < ε/3 := by positivity
  obtain ⟨k,hk⟩ := ((Tail.small betaChi A).eventually_lt_const he).exists
  have hq := ((Tail.free hν).error A k).trans_lt hk
  filter_upwards [Limit.eventually_layer A,
    (Metric.tendsto_nhds.mp (Bridge.entropy hν A k) _ he)] with n hn hn'
  have hs := (Limit.empty n hn k).trans_lt hk
  rw [Real.dist_eq] at hn' ⊢
  rw [abs_sub_comm] at hq
  refine (abs_sub_le _ (regionEntropy (data (sample n)) (block k A)) _).trans_lt ?_
  refine lt_of_le_of_lt (add_le_add le_rfl (abs_sub_le _ (regionEntropy (data ν) (block k A)) _)) ?_
  linarith only [hs,hq,hn']

theorem box (hν : IsFreeBoundaryState betaChi ν) :
    Window.Pulse.Tube.Box (entropy ν) layer record :=
  ⟨tendsto_atTop.mpr Limit.eventually_layer,.of_forall record_law,empty_limit hν⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane
end
