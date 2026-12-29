module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Modulation
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # The derivative of a phase modulation acting on a moving vector -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral

open MeasureTheory Set

variable {q r : ℝ}

open Plane Filter
open scoped Topology

theorem phase_path {v : ℝ → H q} {V : H q} {m : ℝ → ℝ} {M : ℝ}
    (hv : HasDerivAt v V 0) (hm : HasDerivAt m M 0) (hm0 : m 0 = 0)
    (hp : MemLp (fun x : ℝ => (x:ℂ)*v 0 x) 2 (weight q)) :
    HasDerivAt (fun t => phase q (m t) (v t)) (M • Complex.I • momentum q (v 0) + V) 0 := by
  have hf : HasDerivAt (fun t => phase q (m t) (v 0)) (M • Complex.I • momentum q (v 0)) 0 :=
    (phase_deriv (v 0) hp).scomp_of_eq 0 hm hm0.symm
  have ht : Tendsto (fun t => phase q (m t) V) (𝓝[≠] 0) (𝓝 V) := by
    have hh : Tendsto m (𝓝[≠] 0) (𝓝 (m 0)) := hm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [hm0] at hh
    exact (phase_limit V).comp hh
  have hu : Tendsto (fun t => phase q (m t) (slope v 0 t)) (𝓝[≠] 0) (𝓝 V) := by
    refine ht.congr_dist ?_
    simp only [LinearIsometry.dist_map,dist_comm V]
    exact tendsto_iff_dist_tendsto_zero.mp hv.tendsto_slope
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hf.tendsto_slope.add hu).congr' ?_
  filter_upwards with t
  have h := ((phase q (m t)).toContinuousLinearMap.restrictScalars ℝ).map_smul
    (t-0)⁻¹ (v t - v 0)
  change phase q (m t) ((t-0)⁻¹ • (v t-v 0)) = (t-0)⁻¹ • phase q (m t) (v t-v 0) at h
  simp only [slope_def_module,h,map_sub,← smul_add]
  rw [add_comm,sub_add_sub_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral
