module

public import ONModel3D.StatisticalMechanics.Susceptibility.Dual.Coarse
import Mathlib.Analysis.SpecificLimits.Basic

/-! A common geometric majorant for the two partial sums in
neutrality/sum.md. Both summands are bounded at every dyadic index. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Dual

open Pressure

variable {B A C c D r : ℝ}

theorem normalized {a b p : ℝ} (hr : 0 < r) (hc : 0 < c) (he : (a - b) * p = -(1/8)) :
    (r ^ a * (c / r ^ b)) ^ p = c ^ p * r ^ (-(1/8 : ℝ)) := by
  rw [show r ^ a * (c / r ^ b) = c * r ^ (a - b) by rw [Real.rpow_sub hr]; ring,
    Real.mul_rpow hc.le (by positivity), ← Real.rpow_mul hr.le, he]

theorem summand_le {x y : ℝ} (hr : 0 < r) (hc : 0 < c) (hD : 0 < D)
    (hx : c / r ^ (11 / 3 : ℝ) ≤ x) (hy : y ≤ D / r ^ (7 / 5 : ℝ)) (hy' : 0 ≤ y) :
    (r ^ (34 / 9 : ℝ) * x) ^ (-(9 / 8 : ℝ)) + (r ^ (34 / 25 : ℝ) * y) ^ (25 / 8 : ℝ) ≤
      (c ^ (-(9 / 8 : ℝ)) + D ^ (25 / 8 : ℝ)) * r ^ (-(1 / 8 : ℝ)) := by
  rw [add_mul]
  refine add_le_add ?_ ?_
  · refine (Real.rpow_le_rpow_of_nonpos (by positivity)
      (mul_le_mul_of_nonneg_left hx (by positivity)) (by norm_num : -(9/8 : ℝ) ≤ 0)).trans_eq ?_
    exact normalized hr hc (by norm_num)
  refine (Real.rpow_le_rpow (by positivity)
    (mul_le_mul_of_nonneg_left hy (by positivity)) (by norm_num : (0 : ℝ) ≤ 25 / 8)).trans_eq ?_
  exact normalized hr hD (by norm_num)

theorem dyadic (hB : 0 < B) (hA : 0 < A) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ g : ℝ → ℝ, Shape B g → Linear g 1 A → Tile g C →
      (∀ b : ℝ, ∃ D : ℝ, Linear g b D) → DyadicBound g (dual g) K := by
  obtain ⟨c, hc, hl⟩ := pressure_rate hC
  obtain ⟨D, hD, hu⟩ := energy_rate hA hC
  let q := (2 : ℝ) ^ (-(1 / 8 : ℝ))
  let P := c ^ (-(9 / 8 : ℝ)) + D ^ (25 / 8 : ℝ)
  have hq : 0 < q := by unfold q; positivity
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have hP : 0 < P := by unfold P; positivity
  refine ⟨P * (1 - q)⁻¹, mul_pos hP (inv_pos.mpr (sub_pos.mpr hq₁)), ?_⟩
  intro g hg ha ht hs
  have hp (x : ℝ) (hx : 0 < x) : 0 < g x ∧ 0 < dual g x :=
    ⟨gain_pos hC ht hx, positive hB hg hs hx⟩
  refine ⟨hp, fun m => ?_⟩
  calc
    _ ≤ ∑ j ∈ Finset.Icc 1 m, P * q ^ j := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hr : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ one_le_two
      have h := summand_le (zero_lt_one.trans_le hr) hc hD (hl g ht _ hr) (hu g ha ht _ hr)
        (hp _ (by positivity)).2.le
      have he : ((2 : ℝ) ^ j) ^ (-(1/8 : ℝ)) = q ^ j := by
        unfold q
        rw [← Real.rpow_natCast_mul zero_le_two, mul_comm, Real.rpow_mul_natCast zero_le_two]
      rw [he] at h
      exact h
    _ ≤ P * ∑' j : ℕ, q ^ j := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((summable_geometric_of_lt_one hq.le hq₁).sum_le_tsum _
        (fun _ _ => by positivity)) hP.le
    _ = _ := by rw [tsum_geometric_of_lt_one hq.le hq₁]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Dual
