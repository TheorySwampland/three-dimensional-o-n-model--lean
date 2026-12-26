module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Chance.Pair
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Chance.Moment

/-! The source with both endpoints forcibly sampled, including coincident
endpoints. A single random excess dominates all choices of the pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chance

open Finset Moderate
variable {T : Type} [Fintype T] [DecidableEq T] {p h t D L : ℝ}

theorem excess_le (hp : 0 < p) (hp₁ : p ≤ 1/2) (hh : 0 < h) (he : h = p*t)
    (hL : 8 ≤ L) (hD : 0 ≤ D) (d : T → ℝ) (hd : ∀ k, 0 ≤ d k) (hu : ∀ k, d k ≤ D) (i j : T) :
    (∑ ω, coin p ω * excess h t L D d (both ω i j)) ≤ t * Real.exp (-L/2) * D := by
  have ht : 0 < t := pos_of_mul_pos_right (hh.trans_eq he) hp.le
  refine le_trans ?_ (moment hp hp₁ hh he hL hD d hd hu).1
  exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (excess_both ht.le hD d hu ω i j)
    (Variance.coin_nonneg hp.le (by linarith) ω)

theorem excess_sq_le (hp : 0 < p) (hp₁ : p ≤ 1/2) (hh : 0 < h) (he : h = p*t)
    (hL : 8 ≤ L) (hD : 0 ≤ D) (d : T → ℝ) (hd : ∀ k, 0 ≤ d k) (hu : ∀ k, d k ≤ D) (i j : T) :
    (∑ ω, coin p ω * excess h t L D d (both ω i j) ^ 2) ≤ (t*D)^2 * Real.exp (-L/2) := by
  have ht : 0 < t := pos_of_mul_pos_right (hh.trans_eq he) hp.le
  refine le_trans ?_ (moment hp hp₁ hh he hL hD d hd hu).2
  exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (excess_nonneg _ _ _ _ _ _) (excess_both ht.le hD d hu ω i j) _)
      (Variance.coin_nonneg hp.le (by linarith) ω)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chance
end
