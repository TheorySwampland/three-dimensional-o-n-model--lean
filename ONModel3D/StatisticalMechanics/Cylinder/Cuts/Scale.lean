module

public import ONModel3D.StatisticalMechanics.Cylinder.Cuts.Definition
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! Numerical cost of the single-scale choice and the eventual inequalities
needed to absorb the constants in a power of the disk radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cuts

open Filter

def constant : ℝ := 96 * 17^3 * 256 * 16 * Real.exp 24

theorem bound {a n r X c j y : ℝ} (ha : 0 < a) (hn : 0 < n) (hr : 0 < r)
    (hX : 0 ≤ X) (hj : 0 ≤ j)
    (hb : y ^ 2 ≤ c * ((17 * r ^ 2)^3 * j))
    (hc' : a*n/4 * c ≤ 96 * r^2 * n^3)
    (hj' : a*n/4 * j ≤ 256 * r * Real.exp 24 * X)
    (hk : constant ≤ a^2 * r^31) : y ≤ r^20 * Real.sqrt (n * X) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  refine le_of_mul_le_mul_left ?_ (show 0 < (a*n/4)^2 by positivity)
  calc
    (a*n/4)^2 * y^2 ≤ (a*n/4)^2 * (c * ((17 * r ^ 2)^3 * j)) :=
      mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ = (17*r^2)^3 * ((a*n/4*c) * (a*n/4*j)) := by ring
    _ ≤ (17*r^2)^3 * ((96*r^2*n^3) * (256*r*Real.exp 24*X)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hc' hj' (by positivity) (by positivity))
        (by positivity)
    _ = constant * (r^9 * n^3 * X / 16) := by unfold constant; ring
    _ ≤ a^2 * r^31 * (r^9 * n^3 * X / 16) := mul_le_mul_of_nonneg_right hk (by positivity)
    _ = _ := by ring

theorem scale {a α : ℝ} (ha : 0 < a) (hα : 0 < α) (hα' : α < 1/10) :
    ∀ᶠ n : ℝ in atTop, let r := n ^ α;
      1 ≤ r ∧ r^2 ≤ a*n/8 ∧ 32 * n^3 ≤ Real.exp (r / 2) ∧ constant ≤ a^2 * r^31 := by
  have ht := tendsto_rpow_atTop hα
  have hs := tendsto_rpow_atTop (show 0 < 1 - α * 2 by linarith only [hα'])
  have h₁ := (tendsto_exp_mul_div_rpow_atTop (3/α) (1/2) (by norm_num)).comp ht
  have h₂ := (tendsto_pow_atTop (n := 31) (by decide : 31 ≠ (0 : ℕ))).comp ht
  filter_upwards [eventually_gt_atTop (0:ℝ), ht.eventually (eventually_ge_atTop 1),
    hs.eventually (eventually_ge_atTop (8/a)), h₁.eventually (eventually_ge_atTop 32),
    h₂.eventually (eventually_ge_atTop (constant/a^2))] with n hn hr he hf hk
  refine ⟨hr, ?_, ?_, ?_⟩
  · change 8/a ≤ n ^ (1 - α*2) at he
    rw [Real.rpow_sub hn, Real.rpow_one, Real.rpow_mul hn.le, Real.rpow_ofNat,
      div_le_div_iff₀ ha (by positivity)] at he
    linarith only [he]
  · change 32 ≤ Real.exp (1/2 * n^α) / (n^α)^(3/α) at hf
    rw [← Real.rpow_mul hn.le, show α * (3/α) = 3 by field_simp, Real.rpow_ofNat,
      le_div_iff₀ (by positivity), one_div, inv_mul_eq_div] at hf
    exact hf
  · change constant / a^2 ≤ (n^α)^31 at hk
    rw [div_le_iff₀ (by positivity), mul_comm] at hk
    exact hk

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cuts
end
