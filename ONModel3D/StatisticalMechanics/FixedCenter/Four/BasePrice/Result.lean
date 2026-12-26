module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.BasePrice.Likelihood
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.BasePrice.Exchange

/-! Base density comparison for either sign of the lift at one position.
The constant depends only on the inverse temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.BasePrice

open Finset Four.Stream
open scoped InnerProductSpace

variable {N : ℕ+} {V E : Type} [DecidableEq V] [DecidableEq E]
  {C δ : ℝ} (G : Graph N V E)

variable [Fintype E] [Fintype V]

theorem bound (h : Spot.Allow C δ) (hd : Fill.Degree G)
    (θ : ℝ) (neg : Bool) (j : Spot.Site V E) (q : Base N V E)
    (hr : Spot.level G C j (Rotation.turn G θ q) ≤ Spot.size C)
    (hb : ∀ e ∈ Spot.localEdge G j, Fill.InBall C q.2 e) :
    Fill.density G q ≤ constant G.β * Fill.density G (Spot.move G C δ θ neg j q) := by
  have hs := spin_le G hd C δ θ neg j q
  have hp := product_le G h hd θ neg j q hr hb
  have hu : 0 ≤ Fill.spinWeight G q.1 := div_nonneg (Real.exp_pos _).le
    (LeeYang.partition_pos G.continuous_H).le
  refine (mul_le_mul hs hp (prod_nonneg fun _ _ => (Fill.likelihood_pos G.pos _ _).le)
    (hu.trans hs)).trans_eq ?_
  rw [constant, Real.exp_add, Fill.density]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.BasePrice
end
