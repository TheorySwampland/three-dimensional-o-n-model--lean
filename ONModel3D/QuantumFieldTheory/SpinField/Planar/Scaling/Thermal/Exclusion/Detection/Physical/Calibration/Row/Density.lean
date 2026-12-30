module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Angle.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Prefix
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.Equicontinuity

/-! Uniformly bounded operators agreeing eventually on all angular
cylinders agree asymptotically on the entire observed plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Sample

open Filter MeasureTheory StatisticalMechanics
open Thermal.Exclusion.Detection.Positive.Disk (Exterior attach total)
open Positive.Cross.Plane (State)
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Row)
open Angle (Within flag flag_total)
open ContinuousLinearMap (adjoint adjoint_inner_left)
open scoped Topology InnerProductSpace NNReal

variable {h : ℕ} {ι : Type*} {l : Filter ι}

theorem strong_zero (hh : 1 ≤ h) (A : ι → State →L[ℝ] State)
    (hA : ∀ q, ‖A q‖ ≤ 2)
    (hf : ∀ U : Exterior h, ∀ s : Finset Bit, ∀ hs : Within h s,
      ∀ x : Row s, ∀ᶠ q in l, A q (attach U (flag hs x)) = 0) (v : State) :
    Tendsto (fun q => A q v) l (𝓝 0) := by
  have he : Equicontinuous (fun q y => A q y) :=
    (LipschitzWith.uniformEquicontinuous _ (2:ℝ≥0)
      (fun q => (A q).lipschitzWith.weaken (show ‖A q‖₊ ≤ (2:ℝ≥0) from hA q))).equicontinuous
  let K : Submodule ℝ State :=
    { carrier := {y | Tendsto (fun q => A q y) l (𝓝 0)}
      zero_mem' := by simp only [Set.mem_ofPred_eq,map_zero,tendsto_const_nhds]
      add_mem' := by
        intro x y hx hy
        simpa only [Set.mem_ofPred_eq,map_add,add_zero] using
          (show Tendsto (fun q => A q x) l (𝓝 0) from hx).add
            (show Tendsto (fun q => A q y) l (𝓝 0) from hy)
      smul_mem' := by
        intro c x hx
        simpa only [Set.mem_ofPred_eq,map_smul,smul_zero] using
          (show Tendsto (fun q => A q x) l (𝓝 0) from hx).const_smul c }
  have hc : IsClosed (K : Set State) :=
    he.isClosed_setOfPred_tendsto (continuous_const (y := (0 : State)))
  have htop : K.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff]
    refine eq_bot_iff.mpr fun y hy => ?_
    rw [Submodule.mem_bot]
    refine Positive.Disk.total hh y fun U x => ?_
    have hz : adjoint (attach U) y = 0 := by
      refine flag_total _ fun s hs w => ?_
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact hy _ (show attach U (flag hs w) ∈ K from
        tendsto_const_nhds.congr' ((hf U s hs w).mono fun _ hq => hq.symm))
    rw [← adjoint_inner_left,hz,inner_zero_left]
  have hv : v ∈ K.topologicalClosure := by rw [htop]; exact Submodule.mem_top
  exact Submodule.topologicalClosure_minimal _ le_rfl hc hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Sample
end
