module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.End
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! The two ends of a limiting magnetic orbit have only conformal
primary cluster laws. The orbit itself may be nonconstant. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit

open QuantumFieldTheory.SpinField Filter MeasureTheory
open Critical Critical.Interaction NonGaussian Planar.Scaling
open Equator.Rigid.Special (primaryLaws)
open Equator.Orbit (timeAct tendsto_timeAct)
open Equator.Rigid.Special.Axis.MagneticNet (critical_ready critical_primary)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {Q P : FieldLaw 2} {u : ℕ → ℝ}

/-- This includes arbitrary moving real shifts tending to either infinity. -/
theorem primary_of_orbit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hu : Tendsto u atTop atTop ∨ Tendsto u atTop atBot)
    (hl : Tendsto (fun i => timeAct p (u i) Q) atTop (𝓝 P)) :
    P ∈ primaryLaws ν S p := by
  have hc := Equator.probe_trajectory hν hS hp
  obtain ⟨t,ht,hY⟩ := (hc.mem Q).mp hQ
  obtain ⟨_,_,_,_,_,_,hr⟩ := critical_ready hν hS hp
  obtain ⟨htr,hs⟩ := Equator.Quiet.tables hr.angle hr.rate.1
    (D := 2048) (by norm_num) (by norm_num)
  apply critical_primary hν hS hp hr
  refine end_centre hc
    (ProbabilityMeasure.continuous_map (OrderedPhase.continuous_fieldCoordinates (N := 2)))
    ?_ (by norm_num) hr.bounded htr hs ht hu
    (fun j => tendsto_timeAct hν hS hp ht hY (tendsto_const_nhds (x := u j))) hl
  exact fun _ _ h => OrderedPhase.fieldLaw_ext_of_coordinates
    (congrArg ProbabilityMeasure.toMeasure h)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit
