module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Summing a quadratic inverse-distance envelope over the nearby
block centers costs one power of the cutoff radius. The remaining
pairs can use a uniform estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match

open StatisticalMechanics
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Scaling.Equator.Window.Prediction (gap gap_le)

theorem shell_count (S : Finset Site) (x : Site) (k : ℕ) :
    ((S.filter fun y => gap x y = k).card : ℝ) ≤ 26 * (1+(k:ℝ))^2 := by
  cases k with
  | zero =>
    have h : S.filter (fun y => gap x y = 0) ⊆ move x (box 0) :=
      fun _ h => gap_le.mp (Finset.mem_filter.mp h).2.le
    refine (Nat.cast_le.mpr (Finset.card_le_card h)).trans ?_
    rw [move,Finset.card_map,box_card]
    norm_num
  | succ k =>
    have h : S.filter (fun y => gap x y = k+1) ⊆
        move x (box (k+1)) \ move x (box k) := by
      intro y hy
      have he := (Finset.mem_filter.mp hy).2
      rw [Finset.mem_sdiff,← gap_le,← gap_le]
      omega
    have hs : move x (box k) ⊆ move x (box (k+1)) :=
      Finset.map_subset_map.mpr (Critical.Cut.box_subset (Nat.le_succ _))
    refine (Nat.cast_le.mpr (Finset.card_le_card h)).trans ?_
    rw [Finset.card_sdiff_of_subset hs,Nat.cast_sub (Finset.card_le_card hs),
      move,move,Finset.card_map,Finset.card_map,box_card,box_card]
    push_cast
    nlinarith only [Nat.cast_nonneg (α := ℝ) k,sq_nonneg (k:ℝ)]

theorem near_sum (S : Finset Site) (x : Site) (m : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (∑ y ∈ S, if gap x y ≤ m then a / (1+(gap x y:ℝ))^2 else 0) ≤
      26 * (1+(m:ℝ)) * a := by
  let T := S.filter fun y => gap x y ≤ m
  have ht : ∀ y ∈ T, gap x y ∈ Finset.range (m+1) :=
    fun _ hy => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hy).2)
  rw [← Finset.sum_filter,← Finset.sum_fiberwise_of_maps_to (g := gap x) ht]
  have hi (k : ℕ) (_ : k ∈ Finset.range (m+1)) :
      (∑ y ∈ T.filter (fun y => gap x y = k), a / (1+(gap x y:ℝ))^2) ≤ 26*a := by
    let V := T.filter fun y => gap x y = k
    calc
      _ = ∑ _ ∈ V, a / (1+(k:ℝ))^2 := Finset.sum_congr rfl
        fun y hy => by rw [(Finset.mem_filter.mp hy).2]
      _ ≤ 26 * (1+(k:ℝ))^2 * (a / (1+(k:ℝ))^2) := by
        rw [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (shell_count T x k) (by positivity)
      _ = _ := by field_simp
  refine (Finset.sum_le_sum hi).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range,Nat.cast_add,Nat.cast_one]
  ring

theorem radial_sum (S : Finset Site) (x : Site) (m : ℕ) {a b : ℝ} (ha : 0 ≤ a)
    {f : Site → ℝ} (h₁ : ∀ y ∈ S, gap x y ≤ m → f y ≤ a / (1+(gap x y:ℝ))^2)
    (h₂ : ∀ y ∈ S, m < gap x y → f y ≤ b) (hb : 0 ≤ b) :
    (∑ y ∈ S, f y) ≤ 26 * (1+(m:ℝ)) * a + S.card * b := by
  have h (y) (hy : y ∈ S) :
      f y ≤ (if gap x y ≤ m then a / (1+(gap x y:ℝ))^2 else 0) + b := by
    split
    · exact (h₁ y hy ‹_›).trans (le_add_of_nonneg_right hb)
    · rw [zero_add]
      exact h₂ y hy (lt_of_not_ge ‹_›)
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  exact add_le_add (near_sum S x m ha) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match
end
