module

public import ONModel3D.StatisticalMechanics.Susceptibility.Leg.Table
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Gap

/-! Either orientation gives a lower bound for the shifted partition.
The denominator is bounded by removing all site fields at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Leg

open Finset PhaseDiagram
open FixedCenter.Large.Plane (charge tablePartition tablePartition_neg partition_le_table)

variable {V E : Type} [Fintype V] [Fintype E] (u v : E → V)
  {A : E → ℝ} {B : V → ℝ}

theorem field_bound (A : E → ℝ) (hB : ∀ i, 0 ≤ B i) {c : ℝ} (hc : ∑ i, B i ≤ c) :
    XY.partition (charge u v) (Sum.elim A B) 1 ≤
      Real.exp c * XY.partition (charge u v) (Sum.elim A 0) 1 := by
  let d : E ⊕ V → ℝ := Sum.elim 0 B
  have hd (i : E ⊕ V) : 0 ≤ d i := by
    cases i with
    | inl => exact le_rfl
    | inr x => exact hB x
  have ht := XY.partition_le_exp (charge u v) (Sum.elim A B) hd 1
    (t := 1) ⟨zero_le_one, le_rfl⟩
  have he : XY.decrease (Sum.elim A B) d 1 = Sum.elim A 0 := by
    funext i
    cases i <;> simp [XY.decrease, d]
  have hs : ∑ i, d i = ∑ i, B i := by simp [Fintype.sum_sum_type, d]
  rw [hs, he] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hc)
    (XY.partition_pos _ _ _).le)

theorem table_abs [DecidableEq V] (hA : ∀ e, 0 ≤ A e) (hB : ∀ i, 0 ≤ B i)
    (g : V → ℝ) (x y : V) :
    B x / 2 * (B y / 2) * (Real.exp |g y - g x| *
      XY.coefficient (charge u v) (Sum.elim A 0) (pair x y)) ≤
      (tablePartition (charge u v) (Sum.elim A B) (Sum.elim (gradient u v g) 0)).re := by
  rcases le_total (g x) (g y) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact table_lower u v hA hB g x y
  have he : (Sum.elim (gradient u v (-g)) 0 : E ⊕ V → ℝ) = -Sum.elim (gradient u v g) 0 := by
    funext i
    cases i <;> simp [gradient]
    ring
  have ht := table_lower u v hA hB (-g) x y
  rw [he, tablePartition_neg, Pi.neg_apply, Pi.neg_apply, show -g y - -g x = -(g y - g x) by ring] at ht
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  exact ht

theorem gain [DecidableEq V] (hA : ∀ e, 0 ≤ A e) (hB : ∀ i, 0 ≤ B i)
    {c : ℝ} (hc : ∑ i, B i ≤ c) (g : V → ℝ) (x y : V) :
    B x / 2 * (B y / 2) * Real.exp (|g y - g x| - c) *
      (XY.coefficient (charge u v) (Sum.elim A 0) (pair x y) /
        XY.partition (charge u v) (Sum.elim A 0) 1) ≤
      (tablePartition (charge u v) (Sum.elim A B) (Sum.elim (gradient u v g) 0)).re /
        XY.partition (charge u v) (Sum.elim A B) 1 := by
  have hn (d : E ⊕ V) : 0 ≤ Sum.elim A B d := by
    cases d with
    | inl e => exact hA e
    | inr i => exact hB i
  let Z := (tablePartition (charge u v) (Sum.elim A B) (Sum.elim (gradient u v g) 0)).re
  have hz : 0 ≤ Z := (XY.partition_pos _ _ _).le.trans (partition_le_table _ hn _)
  have hd := field_bound u v A hB hc
  refine le_trans ?_ (div_le_div_of_nonneg_left hz (XY.partition_pos _ _ _) hd)
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (table_abs u v hA hB g x y)
    (mul_pos (Real.exp_pos _) (XY.partition_pos _ _ _)).le)
  rw [Real.exp_sub]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Leg
end
