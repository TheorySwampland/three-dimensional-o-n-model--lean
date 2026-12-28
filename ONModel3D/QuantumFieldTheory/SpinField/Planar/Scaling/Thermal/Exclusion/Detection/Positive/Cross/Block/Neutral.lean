module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block.Corner

/-! The neutral projection is the remainder of the nonzero charge
sum. Each finite remainder is a product of positive complements,
so the neutral projection preserves the cone too. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block.Projections

open Filter Function
open ContinuousLinearMap (adjoint)
open scoped InnerProductSpace Topology

variable {Λ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {p : Λ → E →L[ℝ] E} (h : Projections p)

def neutral : E →L[ℝ] E := 1 - h.blocks h 1

theorem expand (x : E) : HasSum (fun i => p i x) (x - h.neutral x) := by
  change HasSum _ (x - (x - h.blocks h 1 x))
  rw [sub_sub_cancel]
  exact (h.blocks_sum h 1 x).congr_fun fun i => (h.idem i x).symm

theorem neutral_self (x y : E) : ⟪h.neutral x,y⟫_ℝ = ⟪x,h.neutral y⟫_ℝ := by
  rw [← ContinuousLinearMap.adjoint_inner_right,neutral,map_sub,ContinuousLinearMap.adjoint_one,
    h.transpose,ContinuousLinearMap.adjoint_one]

theorem vanish (i : Λ) (x : E) : p i (h.neutral x) = 0 := by
  change p i (x - h.blocks h 1 x) = 0
  rw [map_sub,h.output h]
  exact sub_eq_zero.mpr (h.idem i x).symm

theorem annihilate (i : Λ) (x : E) : h.neutral (p i x) = 0 := by
  change p i x - h.blocks h 1 (p i x) = 0
  rw [h.input h]
  exact sub_eq_zero.mpr (h.idem i x).symm

theorem fixed {x : E} (hx : ∀ i, p i x = 0) : h.neutral x = x := by
  have hs := h.expand x
  simp only [hx] at hs
  exact (sub_eq_zero.mp (hs.unique hasSum_zero)).symm

theorem neutral_idem (x : E) : h.neutral (h.neutral x) = h.neutral x :=
  h.fixed fun i => h.vanish i x

theorem neutral_positive {K : Set E} (hc : IsClosed K)
    (hp : ∀ i, ∀ x ∈ K, x - p i x ∈ K) (x : E) (hx : x ∈ K) : h.neutral x ∈ K := by
  classical
  have ht := (tendsto_const_nhds (x := x)).sub (h.expand x)
  rw [sub_sub_cancel] at ht
  refine hc.mem_of_tendsto ht (.of_forall fun s => ?_)
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,sub_zero] using hx
  | @insert i s hi ih =>
    have he : p i (∑ j ∈ s, p j x) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun j hj => h.other i j (by rintro rfl; contradiction) x
    have hh := hp i _ ih
    rw [map_sub,he,sub_zero] at hh
    rw [Finset.sum_insert hi,add_comm,← sub_sub]
    exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block.Projections
end
