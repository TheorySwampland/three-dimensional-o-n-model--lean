module

public import ONModel3D.StatisticalMechanics.CenterKernel.Bridge
import Mathlib.Tactic.Tauto

/-! Split the free volume at the inner boundary, center-kernel/latent.md,
lines 12–20. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open Prism PhaseDiagram.XY.Current
open scoped InnerProductSpace

theorem free_factor {N : ℕ+} {D U : Finset Site} (h : D ⊆ U) (β : ℝ)
    (σ : SpinConfiguration N) :
    freeWeight β U σ = freeWeight β D σ * freeWeight β (U \ D) σ *
      Real.exp (β * ∑ e ∈ bridges D U,
        ⟪(σ (inside D e)).val, (σ (outside D e)).val⟫_ℝ) := by
  have hd : Disjoint (internalBonds D) (internalBonds (U \ D)) :=
    Finset.disjoint_left.mpr fun _ he hf =>
      (Finset.mem_sdiff.mp (mem_internal.mp hf).1).2 (mem_internal.mp he).1
  have hs : internalBonds D ∪ internalBonds (U \ D) ⊆ internalBonds U :=
    Finset.union_subset (internal_mono h) (internal_mono Finset.sdiff_subset)
  have hb : internalBonds U \ (internalBonds D ∪ internalBonds (U \ D)) = bridges D U := by
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_union, mem_internal, mem_bridges]
    tauto
  rw [freeWeight_eq_sum, freeWeight_eq_sum, freeWeight_eq_sum,
    ← Finset.sum_sdiff hs, add_comm, hb, Finset.sum_union hd, mul_add, mul_add,
    Real.exp_add, Real.exp_add]
  congr 3
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold inside outside
  split
  · rfl
  · exact real_inner_comm _ _

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
end
