module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Crossing.Basic

/-! The first moment of a terminal total is unchanged on summing out
the two orientations of each internal step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Crossing

open MeasureTheory Finset PhaseDiagram
open Leaf (Side)
open Five.Angular (Flow)
open scoped Classical

variable {V E : Type} {S : Finset (Side E)} {B z : ℝ}
  {k c k' c' : Side E → ℝ}

variable [Fintype V] [Fintype E] (u v : E → V)
variable [DecidableEq V] [DecidableEq E] {α T : Side E → ℝ} {s : ℝ}

theorem hasSum_weighted_K (ha : 0 ≤ α) (hs : 0 < s) (hT : 0 ≤ T) (t : E → ℝ)
    (i : Side E) :
    HasSum (fun n => Chain.weight u v (fun j => α j * T j) (step (fun j => T j / s)) t n *
      (Arrow.total n i : ℝ)) (Leaf.K u v α t s T i *
        Chain.Z u v (fun j => α j * T j) (step (fun j => T j / s)) t) := by
  have hk := Leaf.strength_nonneg ha hs hT
  have hm := (Arrow.moment_total (Leaf.src u v) (Leaf.dst V) hk (Leaf.bias t) (Leaf.k i)).atom_sum hk
  have hf := (Chain.join E 1).hasSum_iff.mpr ((Chain.relabel E).hasSum_iff.mpr hm)
  unfold step
  rw [Chain.Z_leaf]
  refine hf.prod_fiberwise (fun n => ?_)
  refine ((Chain.hasSum_join u v (fun j => α j * T j) (fun j => T j.1/s) t n).mul_right
    (Arrow.total n i : ℝ)).congr_fun fun r => ?_
  dsimp only [Function.comp_apply]
  rw [Chain.single_sector]
  rfl

theorem hasSum_K (ha : 0 ≤ α) (hs : 0 < s) (hT : 0 ≤ T) (t : E → ℝ) (i : Side E) :
    HasSum (fun n => Chain.law u v (fun j => α j * T j) (step (fun j => T j / s)) t n *
      (Arrow.total n i : ℝ)) (Leaf.K u v α t s T i) := by
  have hk : 0 ≤ (fun j => α j * T j) := fun j => mul_nonneg (ha j) (hT j)
  have hc : 0 ≤ step (fun j => T j / s) := step_nonneg fun j => div_nonneg (hT j) hs.le
  have hz := (Chain.Z_pos u v hk hc t).ne'
  have h := (hasSum_weighted_K u v ha hs hT t i).div_const
    (Chain.Z u v (fun j => α j * T j) (step (fun j => T j / s)) t)
  rw [mul_div_cancel_right₀ _ hz] at h
  exact h.congr_fun fun n => by rw [Chain.law_eq u v _ hc, div_mul_eq_mul_div]

theorem K_le (ha : 0 ≤ α) (hs : 0 < s) (hT : 0 ≤ T) (t : E → ℝ)
    {i : Side E} (hi : i ∈ S) (hB : 0 ≤ B) :
    Leaf.K u v α t s T i ≤ B + tail u v (fun j => α j * T j) (fun j => T j / s) t S B := by
  have hk : 0 ≤ (fun j => α j * T j) := fun j => mul_nonneg (ha j) (hT j)
  have hc : 0 ≤ (fun j => T j / s) := fun j => div_nonneg (hT j) hs.le
  have hh := ((Chain.hasSum_law u v hk (step_nonneg hc) t).mul_right B).add
    (hasSum_tail u v hk hc t S B)
  rw [one_mul] at hh
  refine hasSum_le (fun n => ?_) (hasSum_K u v ha hs hT t i) hh
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ((total_le_count hi n).trans ?_)
    (Chain.law_nonneg _ _ hk (step_nonneg hc) _ _)
  split
  · exact le_add_of_nonneg_left hB
  · rw [add_zero]
    exact le_of_not_gt ‹_›

theorem high (ha : 0 ≤ α) (hs : 0 < s) (hT : 0 ≤ T) (t : E → ℝ)
    {i : Side E} (hi : i ∈ S) (hB : 0 ≤ B) (h : 2 * B ≤ Leaf.K u v α t s T i) :
    Leaf.K u v α t s T i ≤
      2 * tail u v (fun j => α j * T j) (fun j => T j / s) t S B := by
  linarith only [h, K_le u v ha hs hT t hi hB]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Crossing
end
