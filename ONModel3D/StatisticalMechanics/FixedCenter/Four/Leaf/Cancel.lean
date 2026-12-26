module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf.Divergence

/-! Pointwise cancellation for the angular pressure, the identity behind
centerstep/drift.md (10). The divergence is kept in the ordinary density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf

open Finset
open Five.Angular (F Z)
open Moderate.Exchange (tableGain)

variable {V E : Type}

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {u v : E → V} {α T : Side E → ℝ} {t : E → ℝ} {s : ℝ} {i : Side E}

theorem cancel_one (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ) (hs : 0 < s)
    (hT : Pos T) (i : Side E) :
    let m := density u v α 0 s
    let a := gain u v α t s
    (-central u v α t s T i) / s +
      1/2 * secondD a T i + drift u v α 0 s T i * partialD a T i =
      partialD (fun R => m R * z u v α t s R i) T i / m T +
        1/2 * ((z u v α t s T i)^2 - (w u v α t s T i)^2) := by
  dsimp only
  rw [flux_difference u v ha t hs hT, secondD, (second_gain u v ha t hs hT i).eq,
    gradient u v ha t hs hT, divergence_z u v ha t hs hT]
  ring

theorem cancel (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ) (hs : 0 < s)
    (hT : Pos T) :
    let m := density u v α 0 s
    let a := gain u v α t s
    deriv (fun y => gain u v α t y T) s +
      1/2 * ∑ i, secondD a T i + ∑ i, drift u v α 0 s T i * partialD a T i =
      (∑ i, partialD (fun R => m R * z u v α t s R i) T i) / m T +
        1/2 * ∑ i, ((z u v α t s T i)^2 - (w u v α t s T i)^2) := by
  intro m a
  rw [(time_gain u v ha t hs hT).deriv, ← sum_neg_distrib, sum_div, mul_sum, mul_sum, sum_div,
    ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => cancel_one u v ha t hs hT i

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf
end
