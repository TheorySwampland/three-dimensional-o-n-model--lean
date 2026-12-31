module

public import ONModel3D.StatisticalMechanics.Cylinder.Anchor.Tail
public import ONModel3D.StatisticalMechanics.Cylinder.Quadratic.Block
import Mathlib.Tactic

/-! Positive density of diagonal conductance on every translate. The
same constant is used for the radius restriction and the exponential
rate. The upper total field may be as large as L times its square root. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder

open Filter MeasureTheory PhaseDiagram
open Cylinder.Sign (Space period conduct)
open Typical (cube cube_card)

variable {N : ℕ+} {β : ℝ}

theorem Resistance.anchored (hN : 2 ≤ N.val) (hβ : 0 < β)
    (hm : 0 < spontaneousMagnetization N β) (r : ℕ) [NeZero r] :
    Resistance.Anchored N β r Resistance.wide := by
  let j : Fin N := ⟨1,hN⟩
  have hj : j ≠ 0 := fun he => Nat.one_ne_zero (congrArg Fin.val he)
  obtain ⟨q,C,c,hq,hC,hc,hu⟩ := Quadratic.block hN hβ hm hj r
  let d := c/(q+1)*q/2
  have hd : 0 < d := by unfold d; positivity
  refine ⟨q/2,min 1 d,1+C,by positivity,by positivity,by positivity,?_⟩
  filter_upwards [hu] with L hL h hh hV n hn hw i
  let p := period r L
  let B := (cube n).image (fun u => i + p u)
  have hs : B.card ≤ n^3 := Finset.card_image_le.trans_eq (cube_card n)
  have hm' : (n:ℝ) ≤ min (h * Fintype.card (Space r L)) (Real.sqrt L.val) :=
    hw.trans (mul_le_of_le_one_left (by positivity) (min_le_left ..))
  have h₁ := Anchor.diagonal_tail hN hj hβ.le p h B hs hq hc hn (hL h hh hV n hn hm' i)
  refine (measureReal_mono ?_).trans (h₁.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_right _ _)) (Nat.cast_nonneg _))) (by positivity)))
  intro σ hσ
  have he (v : Space r L) : 0 ≤ conduct β p h σ v v :=
    Sign.M_nonneg (Sign.interaction_symm _ _) (Sign.interaction_nonneg hβ.le p)
      (fun _ => hh.le) _ _ _
  exact lt_of_le_of_lt (Finset.sum_image_le_of_nonneg (s := cube n)
    (g := fun u => i + p u) (f := fun v => conduct β p h σ v v)
    (fun v _ => he v)) hσ

theorem Sign.anchors (hN : 2 ≤ N.val) (hβ : 0 < β)
    (hm : 0 < spontaneousMagnetization N β) (r : ℕ) [NeZero r] :
    Sign.Anchors N β r :=
  (Resistance.anchored hN hβ hm r).narrow

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder
