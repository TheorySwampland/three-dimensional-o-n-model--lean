module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block.Operator
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Compute either corner of the block sum and its adjoint.
A closed cone invariant under the individual blocks and finite
addition is invariant under the full sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block.Projections

open Filter Function
open ContinuousLinearMap (adjoint)
open scoped InnerProductSpace Topology

variable {Λ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {p q : Λ → E →L[ℝ] E} (h : Projections p) (k : Projections q) (T : E →L[ℝ] E)

theorem output (i : Λ) (x : E) : p i (h.blocks k T x) = p i (T (q i x)) := by
  have hs := (p i).hasSum (h.blocks_sum k T x)
  refine (hs.unique (hasSum_single i (fun j hj => ?_))).trans (h.idem ..)
  exact h.other _ _ hj.symm _

theorem input (i : Λ) (x : E) : h.blocks k T (q i x) = p i (T (q i x)) := by
  have hs := h.blocks_sum k T (q i x)
  refine (hs.unique (hasSum_single i (fun j hj => ?_))).trans ?_
  · rw [k.other _ _ hj,map_zero,map_zero]
  rw [k.idem]

theorem transpose : adjoint (h.blocks k T) = k.blocks h (adjoint T) := by
  refine ContinuousLinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_left,real_inner_comm y (k.blocks h _ x)]
  have hl := (innerSL ℝ x).hasSum (h.blocks_sum k T y)
  have hr := (innerSL ℝ y).hasSum (k.blocks_sum h (adjoint T) x)
  refine hl.unique (hr.congr_fun fun i => ?_)
  simp only [innerSL_apply_apply]
  rw [← k.self,ContinuousLinearMap.adjoint_inner_right,real_inner_comm,← h.self]

theorem preserves {K : Set E} (hc : IsClosed K) (hz : 0 ∈ K)
    (ha : ∀ x ∈ K, ∀ y ∈ K, x+y ∈ K)
    (hp : ∀ i, ∀ x ∈ K, p i x ∈ K) (hq : ∀ i, ∀ x ∈ K, q i x ∈ K)
    (ht : ∀ x ∈ K, T x ∈ K) (x : E) (hx : x ∈ K) : h.blocks k T x ∈ K := by
  refine hc.mem_of_tendsto (h.blocks_sum k T x) (.of_forall fun s => ?_)
  exact Finset.sum_induction _ _ (fun _ _ hu hv => ha _ hu _ hv) hz
    (fun i _ => hp i _ (ht _ (hq i _ hx)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block.Projections
end
