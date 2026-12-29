module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Weight.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Cycle.Product
import Mathlib.Tactic.Ring

/-! The two-assignment cost factors into one independent pair sum per
slot. The site weights may vanish and the layout may include no slots. -/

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

private theorem split_pair (F : Ω → Ω → ℝ) :
    (∑ a : I → Ω, ∑ b : I → Ω, ∏ i, F (a i) (b i)) =
      (∑ x, ∑ y, F x y)^(Fintype.card I) := by
  rw [← Finset.card_univ,← prod_const]
  rw [Fintype.prod_sum (fun _ : I => fun x : Ω => ∑ y, F x y)]
  exact sum_congr rfl fun a _ => (Fintype.prod_sum (fun i y => F (a i) y)).symm

include hx hw hs hc hh hr

theorem pairCost_le : X.pairCost ≤ C^2 * B^(Fintype.card I) := by
  let F := fun x y => w x * w y * H x y
  have hterm (e d : I → Ω) :
      X.cost e * X.cost d * X.single e d = C^2 * ∏ i, F (e i) (d i) := by
    simp only [hc,single,short,hx,hh,ite_true,F,prod_mul_distrib]
    ring
  simp only [pairCost,hterm,← mul_sum]
  rw [split_pair]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ (Cycle.pair_bound hw hs hr) _)
    (sq_nonneg _)
  exact sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (hw x) (hw y)) (hr.entry x y).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Weight.Layout
end
