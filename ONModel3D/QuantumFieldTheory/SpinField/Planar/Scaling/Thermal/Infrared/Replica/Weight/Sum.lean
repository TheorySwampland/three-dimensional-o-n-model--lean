module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Weight.Sum.Pair
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A direct match uses the unit kernel on the two price legs. For
the two crossed matches the original kernel occupies all four cycle edges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Weight.Layout

open Finset
open StatisticalMechanics

variable {I : Type} [Fintype I] [DecidableEq I] {Ω : Finset Site}
    {w : Ω → ℝ} {H : Ω → Ω → ℝ} {C B : ℝ}

variable (X : Layout I (I → Ω))
    (hx : ∀ e i, X.x e i = (e i).val)
    (hw : ∀ x, 0 ≤ w x) (hs : (∑ x, w x) ≤ 1)
    (hc : ∀ e, X.cost e = C * ∏ i, w (e i))
    (hh : ∀ i (x y : Ω), X.edge i x.val y.val = H x y)
    (hr : Cycle.Row w H B)

private def priceLeg (s : Bool) (H : Ω → Ω → ℝ) (x y : Ω) : ℝ :=
  if !s then H x y else 1

private theorem primary (hs : (∑ i, w i) ≤ 1) (hB : 1 ≤ B)
    (hr : Cycle.Row w H B) (s : Bool) : Cycle.Row w (priceLeg s H) B := by
  cases s with
  | false => exact hr
  | true =>
    refine ⟨hr.nonneg,fun _ _ => ⟨zero_le_one,rfl⟩,fun i => ?_⟩
    simp only [priceLeg,Bool.not_true,Bool.false_eq_true,ite_false,Real.one_rpow,mul_one]
    exact hs.trans (Real.one_le_rpow hB (by norm_num))

omit [DecidableEq I] in
private theorem entry (s : Bool)
    (e f g h : I → Ω) (hx : ∀ a i, X.x a i = (a i).val)
    (hc : ∀ a, X.cost a = C * ∏ i, w (a i))
    (hh : ∀ i (x y : Ω), X.edge i x.val y.val = H x y) :
    X.unit e f s * X.unit g h s * X.twice e f g h s =
      C^4 * ∏ i, w (e i)*w (f i)*w (g i)*w (h i)*priceLeg s H (e i) (f i)*
        priceLeg s H (g i) (h i) * ((if s then H (e i) (f i)*H (g i) (h i) else 0) +
          H (e i) (g i)*H (f i) (h i) + H (e i) (h i)*H (f i) (g i)) := by
  simp only [unit,twice,square,short,hc,hx,hh,priceLeg,prod_mul_distrib]
  ring

include hx hw hs hc hh hr

theorem squareCost_le (s : Bool) (hB : 1 ≤ B) :
    X.squareCost s ≤ C^4 * (3*B^4)^(Fintype.card I) := by
  have hz : 0 ≤ B := hr.nonneg
  have hg := primary hs hB hr s
  have hj (_i : I) (hi : s = true) :
      Cycle.Row w (fun a b => priceLeg s H a b * H a b) B := by
    simpa only [hi,priceLeg,Bool.not_true,Bool.false_eq_true,ite_false,one_mul] using hr
  have ht := Cycle.product (I := fun _ : I => Ω) (w := fun _ => w)
    (G := fun _ => priceLeg s H) (H := fun _ => H)
    (A := fun _ => B) (B := fun _ => B) (D := fun _ => B)
    (fun _ => s) (fun _ => hw) (fun _ => hs) (fun _ => hg) (fun _ => hr) hj
  simp only [squareCost,fun e f g h => entry X s e f g h hx hc hh,← mul_sum]
  refine mul_le_mul_of_nonneg_left (ht.trans ?_) (by positivity)
  rw [← Finset.card_univ,← prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => by split <;> positivity) fun _ _ => ?_
  rw [mul_assoc 2,← pow_add,show (2:ℕ)+2=4 by decide]
  split
  · have he := pow_le_pow_right₀ hB (by decide : (2:ℕ) ≤ 4)
    linarith only [he]
  linarith only [pow_nonneg hz 4]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Weight.Layout
end
