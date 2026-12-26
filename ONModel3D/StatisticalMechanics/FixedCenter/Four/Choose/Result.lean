module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Choose.Expense
import Mathlib.Tactic

/-! For one sign, the increase in squared radial level has a
uniformly bounded density cost. A fresh position admits both signs.
At a retained position all incident edges are unmarked. -/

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

variable [Fintype V] [Fintype E]

theorem bound (hd : Fill.Degree G) (h : Spot.Allow C δ)
    (hv : Resample.Valid G t m Δ C (C * Real.sqrt b))
    (hm : (m:ℝ)*Δ ≤ b) (hsmall : b*C^8 ≤ 1/256)
    (θ : ℝ) (j : Spot.Site V E) (z : Mark E) (p : Pair N V E m)
    (hw : 0 < Bands.weight G t Δ C (C^2) (C * Real.sqrt b) z p)
    (hr : Spot.level G C j (Rotation.turn G θ (Bands.output G z.2 p).1) ≤ Spot.size C) :
    ∃ neg : Bool, Bands.weight G t Δ C (C^2) (C * Real.sqrt b) z p ≤
      cost G.β * Bands.weight G t Δ C (C^2) (C * Real.sqrt b) z
        (Spot.couple G C δ θ neg j z.2 p) := by
  by_cases hj : Spot.patch G z.2 j
  · refine ⟨true,?_⟩
    rw [fresh_eq h θ true hj]
    exact le_mul_of_one_le_left hw.le (one_le_cost _)
  rw [level_eq hj] at hr
  obtain ⟨neg,hs⟩ := Spot.old_sign G j p.1.1 h θ
  have hq : ∀ e ∈ Spot.localEdge G j, Fill.InBall C p.1.1.2 e :=
    fun _ he => retained_ball hw (Spot.off G he hj)
  have hb := BasePrice.bound G h hd θ neg j p.1.1 hr hq
  refine ⟨neg,weight_bound h hv.size hj hb ?_⟩
  exact LocalPath.bound G t z.1 h hd hv.size hm hsmall j p.1 θ neg hr hs hq
    (fun i hi => (Label.path_of_prob hv.radius (prob_ne hw) (Spot.off G hi hj)).le)
    (fun i hi => Label.count_of_prob (prob_ne hw) (Spot.off G (Spot.edge_of_mem G hi) hj))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Choose
end
