module

public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.Metrizable.Basic

/-! A bounded sequence in a real Hilbert space has a weakly convergent
subsequence. Sequential Banach–Alaoglu applies to the closed span of the
sequence. Orthogonal projection then handles every ambient test vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral

open Filter TopologicalSpace
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem subseq_inner_of_separable [SeparableSpace H]
    (x : ℕ → H) (C : ℝ) (hx : ∀ n, ‖x n‖ ≤ C) :
    ∃ (k : ℕ → ℕ) (y : H), StrictMono k ∧ ‖y‖ ≤ C ∧
      ∀ z : H, Tendsto (fun j => ⟪z,x (k j)⟫_ℝ) atTop (𝓝 ⟪z,y⟫_ℝ) := by
  let d (n : ℕ) : WeakDual ℝ H := StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H (x n))
  have hd (n : ℕ) :
      d n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) C := by
    change dist (InnerProductSpace.toDual ℝ H (x n)) 0 ≤ C
    rw [dist_zero_right, LinearIsometryEquiv.norm_map]
    exact hx n
  obtain ⟨f,hf,k,hk,hl⟩ := WeakDual.isSeqCompact_closedBall ℝ H 0 C hd
  obtain ⟨y,hy⟩ := (InnerProductSpace.toDual ℝ H).surjective f.toStrongDual
  refine ⟨k,y,hk,?_,fun z => ?_⟩
  · change dist f.toStrongDual 0 ≤ C at hf
    rwa [dist_zero_right, ← hy, LinearIsometryEquiv.norm_map] at hf
  · have ht := ((WeakDual.eval_continuous (𝕜 := ℝ) z).tendsto f).comp hl
    change Tendsto (fun j => ⟪x (k j),z⟫_ℝ) atTop (𝓝 (f.toStrongDual z)) at ht
    rw [← hy, InnerProductSpace.toDual_apply_apply] at ht
    simpa only [real_inner_comm z] using ht

theorem exists_subseq_inner_tendsto_bound (x : ℕ → H) (C : ℝ) (hx : ∀ n, ‖x n‖ ≤ C) :
    ∃ (k : ℕ → ℕ) (y : H), StrictMono k ∧ ‖y‖ ≤ C ∧
      ∀ z : H, Tendsto (fun j => ⟪z,x (k j)⟫_ℝ) atTop (𝓝 ⟪z,y⟫_ℝ) := by
  let V := (Submodule.span ℝ (Set.range x)).topologicalClosure
  have hs : IsSeparable (V : Set H) :=
    ((Set.countable_range x).isSeparable.span (R := ℝ)).closure
  have : SeparableSpace V := hs.separableSpace
  have : CompleteSpace V :=
    (Submodule.span ℝ (Set.range x)).isClosed_topologicalClosure.isComplete.completeSpace_coe
  let u (n : ℕ) : V :=
    ⟨x n, Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self n))⟩
  obtain ⟨k,y,hk,hy,hl⟩ := subseq_inner_of_separable u C (fun n => hx n)
  refine ⟨k,y,hk,hy,fun z => ?_⟩
  simpa only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right] using
    hl (V.orthogonalProjectionOnto z)

theorem exists_subseq_inner_tendsto (x : ℕ → H) (C : ℝ) (hx : ∀ n, ‖x n‖ ≤ C) :
    ∃ (k : ℕ → ℕ) (y : H), StrictMono k ∧
      ∀ z : H, Tendsto (fun j => ⟪z,x (k j)⟫_ℝ) atTop (𝓝 ⟪z,y⟫_ℝ) := by
  obtain ⟨k,y,hk,_,hl⟩ := exists_subseq_inner_tendsto_bound x C hx
  exact ⟨k,y,hk,hl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral
end
