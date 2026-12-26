module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill.Density
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Outside.Cutoff
import Mathlib.Tactic

/-! The Gaussian price for changing a mean is linear in the cutoff.
The old marked centers are not estimated, and their full likelihood
is retained on the reverse replacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill

open MeasureTheory Finset
open Four.Stream
open LeeYang (prior)
open scoped ENNReal

variable {N : ℕ+} {V E : Type} [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {I : Finset E} {β K R Δ : ℝ} {m : ℕ}

def price (β K : ℝ) : ℝ := (4 + 16 * β) * (1 + K)

theorem likelihood_eq (hβ : 0 < β) (a z : ℂ) :
    likelihood β a z = Real.exp ((‖z‖ ^ 2 - ‖z-a‖ ^ 2) / (2 * β)) := by
  unfold likelihood Normal.pdf
  rw [sub_zero, mul_div_mul_left _ _ (by positivity), ← Real.exp_sub]
  congr 1
  ring

theorem likelihood_zero (hβ : 0 < β) (z : ℂ) : likelihood β 0 z = 1 := by
  simp [likelihood_eq hβ]

private theorem norm_cost (hβ : 0 < β) (hK : 1 ≤ K) {a b z : ℂ}
    (ha : ‖a‖ ≤ 2 * β) (hb : ‖b‖ ≤ 2 * β) (hz : ‖z‖ ≤ K) :
    ‖z - b‖ ^ 2 - ‖z - a‖ ^ 2 ≤ price β K * (2 * β) := by
  have h1 : ‖z - b‖ ≤ ‖z - a‖ + 4 * β := by
    have hx := norm_add_le (z - a) (a - b)
    rw [sub_add_sub_cancel] at hx
    linarith only [hx, norm_sub_le a b, ha, hb]
  have h2 : ‖z - a‖ ≤ K + 2 * β := (norm_sub_le _ _).trans (add_le_add hz ha)
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  unfold price
  nlinarith only [h3, mul_le_mul_of_nonneg_left h2 hβ.le,
    mul_nonneg (sq_nonneg β) (show 0 ≤ K by linarith), hβ]

theorem likelihood_le (hβ : 0 < β) (hK : 1 ≤ K) {a b z : ℂ}
    (ha : ‖a‖ ≤ 2 * β) (hb : ‖b‖ ≤ 2 * β) (hz : ‖z‖ ≤ K) :
    likelihood β a z ≤ Real.exp (price β K) * likelihood β b z := by
  rw [likelihood_eq hβ, likelihood_eq hβ, ← Real.exp_add, Real.exp_le_exp, ← sub_le_iff_le_add,
    ← sub_div, div_le_iff₀ (by positivity : 0 < 2 * β)]
  linarith only [norm_cost hβ hK ha hb hz]

variable [Fintype E]

theorem likelihood_replace (G : Graph N V E) (I : Finset E) (hK : 1 ≤ K) (x y : Base N V E)
    (hx : Keep K I x) (hy : weight G.β K I y.2 ≠ 0) (j : Center E) :
    likelihood G.β (G.μ x.1 j) (x.2 j) ≤
      Real.exp (if j ∈ centers (touched G I) then price G.β K else 0) *
      likelihood G.β (G.μ (replace G I x y).1 j) ((replace G I x y).2 j) *
      (if j ∈ centers I then
        likelihood G.β (G.μ (replace G I y x).1 j) ((replace G I y x).2 j)
       else 1) := by
  by_cases hj : j.1 ∈ I
  · have hu := replace_marked G x y hj
    have hv := replace_marked G y x hj
    rw [ite_eq_left ((mem_centers _).mpr (subset_touched G I hj)),
      ite_eq_left ((mem_centers _).mpr hj), hu.1, hu.2, hv.1, hv.2]
    have h := likelihood_le G.pos hK (a := 0) (by simp; exact G.pos.le)
      (Outside.mean_le G y.1 j) (weight_support hy hj)
    rw [likelihood_zero G.pos] at h
    exact le_mul_of_one_le_left (likelihood_pos G.pos _ _).le h
  rw [ite_eq_right (mt (mem_centers j).mp hj), mul_one]
  by_cases ht : j.1 ∈ touched G I
  · have hc : (replace G I x y).2 j = x.2 j :=
      piecewise_eq_of_notMem _ _ _ (mt (mem_centers j).mp hj)
    rw [ite_eq_left ((mem_centers j).mpr ht), hc]
    exact likelihood_le G.pos hK (Outside.mean_le G x.1 j)
      (Outside.mean_le G (replace G I x y).1 j) (hx j.1 hj j.2)
  obtain ⟨hu,hv⟩ := replace_untouched G x y ht
  rw [ite_eq_right (mt (mem_centers j).mp ht), Real.exp_zero, one_mul, hu, hv]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill
end
