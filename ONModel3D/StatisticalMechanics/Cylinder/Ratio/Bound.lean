module

public import ONModel3D.StatisticalMechanics.Cylinder.Ratio.Diagonal
import Mathlib.Tactic

/-! For positive integer aspect ratio the mode correlations are at most one quarter. This keeps both variance ratios below two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ratio

open Finset Filter MeasureTheory ProbabilityTheory FixedCenter Mehler Restriction Rotor
open scoped ComplexConjugate
open scoped Topology Matrix NNReal Real

variable {s t u v : ℝ}

variable {N L : ℕ+} {r R M : ℕ} {S : Finset Label} {τ : Momentum → ℂ}

theorem half_le (hr : 0 < r) (k : Mode) : half r k ≤ 1 / 4 := by
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have h₁ : 2 * Real.pi ≤ Shape.omega k :=
    le_mul_of_one_le_right (by positivity) (Energy.length_ge k)
  have h₂ := le_mul_of_one_le_left (omega_pos k).le hr'
  rw [half, Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
  refine le_trans ?_ (Real.add_one_le_exp _)
  linarith only [h₁, h₂, Real.pi_gt_three]

theorem half_anti (h : r ≤ R) (k : Mode) : half R k ≤ half r k := by
  rw [half, half, Real.exp_le_exp, neg_le_neg_iff]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (omega_pos k).le) (by norm_num)

theorem spread_range (ht : t ∈ Set.Ioo (0 : ℝ) 1) (ht' : t ≤ u) (hu : u ≤ 1 / 4) :
    spread t ∈ Set.Icc (1 : ℝ) (1 + 3 * u) := by
  rw [spread, Set.mem_Icc, le_div_iff₀ (sub_pos.mpr ht.2),
    div_le_iff₀ (sub_pos.mpr ht.2)]
  refine ⟨by linarith [ht.1], ?_⟩
  have h : 0 ≤ t * (1 - 3 * t) := mul_nonneg ht.1.le (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr ht') (sub_pos.mpr ht.2).le]

theorem cost_bound (hu : u ≤ 1 / 4) (ht : 1 - 3 * u ≤ t) (ht' : t ≤ 1 + 3 * u) :
    cost t ≤ Real.exp (12 * u) := by
  have hp : 0 < 1 - 3 * u := by linarith
  have h : 1 - 3 * u ≤ √(t * (2 - t)) := by
    apply Real.le_sqrt_of_sq_le
    exact (sq (1 - 3 * u)).le.trans (mul_le_mul ht (by linarith) hp.le (hp.le.trans ht))
  calc
    cost t ≤ (1 - 3 * u)⁻¹ := (inv_le_inv₀ (hp.trans_le h) hp).mpr h
    _ ≤ 12 * u + 1 := by
      rw [← one_div, div_le_iff₀ hp]
      nlinarith [mul_nonneg (show 0 ≤ u by linarith) (show 0 ≤ 1 - 4 * u by linarith)]
    _ ≤ _ := Real.add_one_le_exp _

theorem ratio_range (hu : u ≤ 1 / 4)
    (hs : s ∈ Set.Icc (1 : ℝ) (1 + 3 * u)) (ht : t ∈ Set.Icc (1 : ℝ) (1 + 3 * u)) :
    s / t ∈ Set.Ioo (0 : ℝ) 2 ∧ cost (s / t) ≤ Real.exp (12 * u) := by
  have hp : 0 < t := zero_lt_one.trans_le ht.1
  have lo : 1 - 3 * u ≤ s / t := by
    rw [le_div_iff₀ hp]
    exact (mul_le_mul_of_nonneg_left ht.2 (by linarith : 0 ≤ 1 - 3 * u)).trans
      (le_trans (by nlinarith [sq_nonneg u] : (1 - 3 * u) * (1 + 3 * u) ≤ 1) hs.1)
  have hi : s / t ≤ 1 + 3 * u :=
    (div_le_self (zero_le_one.trans hs.1) ht.1).trans hs.2
  exact ⟨⟨by linarith, by linarith⟩, cost_bound hu lo hi⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ratio
end
