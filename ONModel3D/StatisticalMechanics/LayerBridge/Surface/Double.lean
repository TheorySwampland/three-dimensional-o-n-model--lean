module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.FaceAverage
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Area
import all ONModel3D.StatisticalMechanics.LayerChain.Root
import Mathlib.Algebra.BigOperators.Field

/-! Averaging over a fixed small square before taking the large face
average, uniformly over bounded functions, os/vector/surface.md,
lines 3–10 and 42–52. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open Filter LayerChain
open scoped Topology

private theorem abs_sub_average_le {S : Finset Site} (hs : 0 < (S.card : ℝ))
    {A B : ℝ} {g : Site → ℝ} (h : ∀ y ∈ S, |A - g y| ≤ B) :
    |A - (∑ y ∈ S, g y) / (S.card : ℝ)| ≤ B := by
  rw [← mul_div_cancel_left₀ A hs.ne', ← sub_div, abs_div, abs_of_pos hs, div_le_iff₀ hs,
    ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact (Finset.sum_le_card_nsmul _ _ B h).trans_eq (by rw [nsmul_eq_mul, mul_comm])

theorem eventually_double (k : Fin 3) (b : ℕ) (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L in atTop, ∀ f : Site → ℝ, (∀ x, |f x| ≤ C) →
      |(∑ x ∈ face k L, f x) / ((face k L).card : ℝ) -
        (∑ x ∈ face k L, (∑ y ∈ face k b, f (x+y)) / ((face k b).card : ℝ)) /
          ((face k L).card : ℝ)| ≤ ε := by
  have ht := (tendsto_face_collar k b).mul_const (C+C)
  rw [zero_mul] at ht
  filter_upwards [ht.eventually_lt_const he] with L hL f hf
  rw [← sub_div, abs_div, abs_of_pos (area_pos k L), ← Finset.sum_div, Finset.sum_comm]
  refine le_trans ?_ hL.le
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right (abs_sub_average_le (area_pos k b) ?_) (area_pos k L).le
  intro y hy
  have hm := LayerChain.sum_error (move_face_subset hy L) hf
  have hi := LayerChain.sum_error (face_mono k (Nat.le_add_right L b)) hf
  rw [move, Finset.sum_map, Finset.card_map] at hm
  rw [abs_sub_comm] at hi
  simp only [fun x => add_comm x y]
  rw [mul_add]
  exact (abs_sub_le _ _ _).trans (add_le_add hi hm)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
