module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Cube

/-! Translate the selected sites to the origin before estimating a
row by the susceptibility. The same translation bounds the number
of selected sites without any condition on the averaging center. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring

open NonGaussian QFTInfra.Foundation
open Harmonic.Spatial (unit unit_pos point)

variable {ν : State} {z : UnitFn} {n : ℕ} {r δ : ℝ} {i : Site}
    {U : Finset Site} {x : Point 2}

theorem sum_link_le (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (hδ : 0 ≤ δ)
    (hU : ∀ j ∈ U, dist (point n i) (point n j) ≤ δ) :
    ∑ j ∈ U, link ν z n i j ≤ spinUnit z n ^ 2 * boxSum ν (reach n δ) := by
  have hs (j : Site) : twoPoint ν (i - j) = twoPoint ν (j - i) := by
    rw [← Threshold.twoPoint_neg hν (i - j), neg_sub]
  simp only [link, hs, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  apply Critical.sum_spinTwoPoint_le (Threshold.twoPoint_nonneg hν)
  intro j hj
  rw [mem_box_reach_iff hδ, dist_comm]
  exact hU j hj

theorem card_near_le (hδ : 0 ≤ δ) (hU : ∀ j ∈ U, dist (point n i) (point n j) ≤ δ) :
    U.card ≤ (box (reach n δ)).card :=
  Finset.card_le_card_of_injOn (fun j => i - j)
    (fun j hj => (mem_box_reach_iff hδ n i j).mpr (hU j hj)) sub_right_injective.injOn

theorem avg_le_of_scaled_sum {F : Site → ℝ} {c : ℝ} (hr : 0 < r) (hc : 0 ≤ c)
    (hs : unit n ^ 3 * (∑ j ∈ cube n x r, F j) ≤ c * r ^ 3) :
    avg n x r F ≤ c := by
  rw [avg, div_le_iff₀ (Nat.cast_pos.mpr (cube_card_pos n x r))]
  apply le_of_mul_le_mul_left _ (pow_pos (unit_pos n) 3)
  exact hs.trans ((mul_le_mul_of_nonneg_left (cube_card_lower hr n x) hc).trans_eq
    (mul_left_comm _ _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring
