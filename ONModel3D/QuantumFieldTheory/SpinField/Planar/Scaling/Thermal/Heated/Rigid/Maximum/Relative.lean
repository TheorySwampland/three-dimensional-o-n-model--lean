module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Turn
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Budget.Run
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Detection.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Scale.Reject
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Extract

/-! An endpoint with arbitrarily large readings would support a visible primary maximum.
Finite thermal ratios are excluded locally and unbounded ratios by infrared extraction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical Filter Reheat

variable {ν : Collision.State} {S : LatticeFamily} {hS : IsRawField S} {p : RealTest}

theorem relative_of_vanish (b : Insertion.Base ν S hS p)
    (hv : Local.Result ν) : EndpointEstimate ν S p := by
  intro u Q P h hz η ho c C hg hc _ hend hL
  have hT := b.recovers.tendsto_T b.free b.nonzero
  have hl := axis_limit b.free hS b.nonzero h hT zero_le_one
  obtain ⟨good,he,hx⟩ := Truncate.IR.extract hS h hT zero_le_one hz hl ho hg hc hend
  obtain ⟨s,v,hn,hv'⟩ := Maximum.good_run b h hz ho.strict hL good he
  refine s.reject (S := S) hv Maximum.Run.visible fun hr => ?_
  have hR : ∀ i, s.R i ≤ s.L i * u (v i) := by
    intro i
    rw [← show s.n i = u (v i) from congrFun hn i]
    exact (s.d i).width
  have ht : Tendsto (fun i => (s.R i:ℝ)/u (v i)) atTop atTop := by
    unfold Maximum.Run.ratio at hr
    rw [hn] at hr
    exact hr
  obtain ⟨k,Y,hk,_,M,hw,hβ,hμ,hD⟩ := hx s.L v s.R hv' (fun i => (s.d i).large) hR ht
  refine ⟨k,hk.tendsto_atTop,Y,_,M,hw,?_,?_,hD⟩
  · rw [hβ]
    funext i
    change _ = temperature _ _ (s.n (k i)) _
    rw [hn]
    rfl
  · rw [hμ]
    funext i
    change _ = row _ _ (s.n (k i))
    rw [hn]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid
