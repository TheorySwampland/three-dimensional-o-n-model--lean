module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Choose.Ball
import Mathlib.Tactic

/-! The discrete marking law is unchanged for either sign. A lift
of the fresh world therefore leaves the entire pair weight unchanged. -/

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

theorem keep_eq (G : Graph N V E) (h : Spot.Allow C δ) (θ : ℝ) (neg : Bool)
    (j : Spot.Site V E) (x : World N V E m) (K R : ℝ) (n : Flow (Side E)) (e : E) :
    Label.keep C K R n (Spot.revise G C δ θ neg j x) e = Label.keep C K R n x e := by
  have he : Label.Eligible C K n (Spot.revise G C δ θ neg j x).1 e ↔ Label.Eligible C K n x.1 e :=
    eligible_iff G h θ neg j x.1 K n e
  unfold Label.keep
  by_cases hp : Label.Eligible C K n x.1 e
  · rw [ite_eq_left (he.mpr hp), ite_eq_left hp]
    rfl
  rw [ite_eq_right (mt he.mp hp), ite_eq_right hp]

variable [Fintype E]

theorem prob_eq (G : Graph N V E) (h : Spot.Allow C δ) (θ : ℝ) (neg : Bool)
    (j : Spot.Site V E) (x : World N V E m) (K R : ℝ) (z : Mark E) :
    Label.prob C K R z.1 (Spot.revise G C δ θ neg j x) z.2 = Label.prob C K R z.1 x z.2 := by
  simp only [Label.prob, keep_eq G h]

variable [Fintype V] {z : Mark E} {p : Pair N V E m} {j : Spot.Site V E}

theorem fresh_eq (h : Spot.Allow C δ) (θ : ℝ) (neg : Bool) (hj : Spot.patch G z.2 j) :
    Bands.weight G t Δ C K R z (Spot.couple G C δ θ neg j z.2 p) =
      Bands.weight G t Δ C K R z p := by
  simp only [Bands.weight, Integrate.share, Label.density, Spot.couple, ite_eq_left hj,
    Prod.map_fst, Prod.map_snd, id_eq, worldWeight_eq G h]

omit [DecidableEq V] in
theorem density_ne (hw : 0 < Bands.weight G t Δ C K R z p) :
    Label.density G Δ C K R t z.1 z.2 p.1 p.2 ≠ 0 :=
  (div_ne_zero_iff.mp (right_ne_zero_of_mul hw.ne')).1

omit [DecidableEq V] in
theorem prob_ne (hw : 0 < Bands.weight G t Δ C K R z p) :
    Label.prob C K R z.1 p.1 z.2 ≠ 0 :=
  Label.prob_ne_zero (density_ne hw)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Choose
end
