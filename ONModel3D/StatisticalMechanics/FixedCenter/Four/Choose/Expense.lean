module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Choose.Projection
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.LocalPath.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.BasePrice.Result
import Mathlib.Tactic

/-! The retained label has the same marker probability and fresh
factor. Its density changes by the base likelihood and the mass
of the recorded path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Choose

open MeasureTheory Finset
open Four.Stream
open Four.Integrate (Pair Mark)
open Leaf (Side)
open Five.Angular (Flow)
open scoped ENNReal

variable {N : ℕ+} {V E : Type} [DecidableEq E] [DecidableEq V]
  {G : Graph N V E} {m : ℕ} {Δ C δ b K R : ℝ} {t : E → ℝ}

def cost (β : ℝ) := 1 + BasePrice.constant β * Keep.A

theorem one_le_cost (β : ℝ) : 1 ≤ cost β :=
  le_add_of_nonneg_right (mul_pos (BasePrice.constant_pos _) Keep.A_pos).le

theorem cost_pos (β : ℝ) : 0 < cost β := zero_lt_one.trans_le (one_le_cost _)

variable [Fintype V] [Fintype E] {j : Spot.Site V E} {z : Mark E} {p : Pair N V E m}
  {θ : ℝ} {neg : Bool}

theorem share_bound (h : Spot.Allow C δ)
    (hm : Likelihood.mass G Δ t z.1 p.1 ≤
      Keep.A * Likelihood.mass G Δ t z.1 (Spot.revise G C δ θ neg j p.1)) :
    Integrate.share G t Δ C K R z p ≤ Keep.A *
      Integrate.share G t Δ C K R z (Spot.revise G C δ θ neg j p.1,p.2) := by
  rw [Integrate.share, Integrate.share, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Tilted.mass_pos G t).le
  simp only [Label.density, prob_eq G h θ neg j p.1 K R z]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hm (Label.prob_nonneg _ _ _ _ _ _))
    (Fill.worldWeight_nonneg _ _ _ _ _ _)).trans_eq ?_
  ring

theorem weight_bound (h : Spot.Allow C δ) (hΔ : 0 < Δ)
    (hj : ¬Spot.patch G z.2 j)
    (hb : Fill.density G p.1.1 ≤ BasePrice.constant G.β *
      Fill.density G (Spot.move G C δ θ neg j p.1.1))
    (hm : Likelihood.mass G Δ t z.1 p.1 ≤
      Keep.A * Likelihood.mass G Δ t z.1 (Spot.revise G C δ θ neg j p.1)) :
    Bands.weight G t Δ C K R z p ≤ cost G.β *
      Bands.weight G t Δ C K R z (Spot.couple G C δ θ neg j z.2 p) := by
  let y := (Spot.revise G C δ θ neg j p.1,p.2)
  have hy : Spot.couple G C δ θ neg j z.2 p = y := by rw [Spot.couple, ite_eq_right hj]; rfl
  rw [hy]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (show BasePrice.constant G.β * Keep.A ≤ cost G.β from le_add_of_nonneg_left zero_le_one)
    (Bands.weight_nonneg G t hΔ C K R z y))
  refine (mul_le_mul hb (share_bound h hm) (Integrate.share_nonneg G t hΔ C K R z p)
    ((Fill.density_pos G _).le.trans hb)).trans_eq ?_
  rw [mul_mul_mul_comm]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Choose
end
