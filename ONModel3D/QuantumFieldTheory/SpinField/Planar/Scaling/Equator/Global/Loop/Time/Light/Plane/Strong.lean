module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Topology.UniformSpace.Equicontinuity

/-! # Strong approximation by contractions on a total family -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane

open Filter
open scoped Topology InnerProductSpace

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem strong_of_total {l : Filter I} {D : Set H}
    (hd : (Submodule.span ℂ D).topologicalClosure = ⊤)
    (T : I → H →L[ℂ] H) (hb : ∀ i, ‖T i‖ ≤ 1)
    (h : ∀ x ∈ D, Tendsto (fun i => T i x) l (𝓝 x)) (x : H) :
    Tendsto (fun i => T i x) l (𝓝 x) := by
  let R : Submodule ℂ H :=
    { carrier := {y | Tendsto (fun i => T i y) l (𝓝 y)}
      zero_mem' := by simp [tendsto_const_nhds]
      add_mem' := by
        intro a b ha hb
        simpa only [Set.mem_ofPred_eq,map_add] using
          (show Tendsto (fun i => T i a) l (𝓝 a) from ha).add
            (show Tendsto (fun i => T i b) l (𝓝 b) from hb)
      smul_mem' := by
        intro c a ha
        simpa only [Set.mem_ofPred_eq,map_smul] using
          (show Tendsto (fun i => T i a) l (𝓝 a) from ha).const_smul c }
  have he : Equicontinuous (fun i y => T i y) := by
    refine (LipschitzWith.uniformEquicontinuous _ 1 (fun i => ?_)).equicontinuous
    exact (T i).lipschitzWith.weaken (show ‖T i‖₊ ≤ 1 from hb i)
  have hc : IsClosed (R : Set H) :=
    he.isClosed_setOfPred_tendsto continuous_id
  have hs : (Submodule.span ℂ D).topologicalClosure ≤ R :=
    Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr h) hc
  rw [hd] at hs
  exact hs (show x ∈ (⊤ : Submodule ℂ H) from Submodule.mem_top)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane
end
