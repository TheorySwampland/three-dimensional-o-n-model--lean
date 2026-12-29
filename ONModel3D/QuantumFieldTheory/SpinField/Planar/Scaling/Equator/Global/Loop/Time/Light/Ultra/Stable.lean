module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Regular
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.Topology.Sequences

/-! # The subspace of continuous complex-time orbits is closed -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Ultra.Flow

open Filter Set Complex
open scoped Topology InnerProductSpace ComplexConjugate

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
  (D : Flow E) (U : Ultrafilter ι)

def stable : Submodule ℂ (Space U E) where
  carrier := {x | ContinuousOn (fun z => D.evolution U z x) {z : ℂ | 0 ≤ z.im}}
  zero_mem' := by simp [continuousOn_const]
  add_mem' := by
    intro x y hx hy
    have h : ContinuousOn (fun z => D.evolution U z x) {z : ℂ | 0 ≤ z.im} := hx
    have h' : ContinuousOn (fun z => D.evolution U z y) {z : ℂ | 0 ≤ z.im} := hy
    simpa only [mem_ofPred_eq,map_add] using! h.add h'
  smul_mem' := by
    intro c x hx
    have h : ContinuousOn (fun z => D.evolution U z x) {z : ℂ | 0 ≤ z.im} := hx
    simpa only [mem_ofPred_eq,map_smul] using! h.const_smul c

theorem stable_closed : IsClosed (D.stable U : Set (Space U E)) := by
  refine IsSeqClosed.isClosed fun y x hy hx => ?_
  have hu : TendstoUniformlyOn (fun n z => D.evolution U z (y n))
      (fun z => D.evolution U z x) atTop {z : ℂ | 0 ≤ z.im} := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hx ε hε] with n hn z hz
    rw [dist_comm,dist_eq_norm,← map_sub]
    exact ((D.evolution U z).le_opNorm _).trans_lt
      ((mul_le_of_le_one_left (norm_nonneg _) (D.evolution_bound U hz)).trans_lt
        (by rwa [dist_eq_norm] at hn))
  exact hu.continuousOn (Eventually.frequently (.of_forall fun n => hy n))

theorem regular_le_stable (h : ∀ t : ℝ, 0 < t → ∀ x : sections E,
    ContinuousOn (fun z => D.evolution U (z+t*I) (vector U x)) {z : ℂ | 0 ≤ z.im}) :
    D.regular U ≤ D.stable U := by
  apply Submodule.topologicalClosure_minimal _ _ (D.stable_closed U)
  apply Submodule.span_le.mpr
  rintro _ ⟨t,ht,x,rfl⟩
  exact (h t ht x).congr fun z hz => by
    dsimp only
    rw [D.evolution_add U hz (by simpa using ht.le : 0 ≤ ((t:ℂ)*I).im)]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Ultra.Flow
end
