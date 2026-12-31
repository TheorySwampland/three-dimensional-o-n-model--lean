module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form.Entry
public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form.First
import Mathlib.Tactic

/-! Uniform row bound for the fourth moments of the derivatives
of a general conditional load. The same constant works for every
symmetric coefficient matrix and every longitudinal vector satisfying
the stated unit bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form

open Finset MeasureTheory
open Sign (axis action)
open FixedCenter.Large.Sign (flip Blind)
open scoped InnerProductSpace

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {N : ℕ+}
    {β h K : ℝ} {p : Site →+ T} {c : Fin N}
    {d : T → T → ℝ} {w : T → ℝ} {a : T → T → ℝ}
    {μ : Measure (T → Spin N)} [IsProbabilityMeasure μ]

def secondCost (β K : ℝ) :=
  (22 * scale β + 16 * scale β ^ 2 * (49*K)) * (49*K) +
    5 + 4 * 1 +
    4 * scale β * (49*K + 49*K) +
    8 * (scale β + 6 * β) * (49*K) +
    6 * (scale β * scale β) * (8 * 2 * (49*K)^2)

omit [IsProbabilityMeasure μ] in
theorem sum_entry (hd : Regular d w) (ha : Budget μ (action β p h) K a) (hb : 0 ≤ β) (i : T) :
    ∑ j, entryCost d w β K p a i j ≤ secondCost β K := by
  have hs := scale_nonneg hb
  have hk := ha.K_nonneg
  have hw := ha.wide p
  unfold entryCost secondCost
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_diag, one_mul]
  refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_) ?_
  · exact mul_le_mul_of_nonneg_left (hw.row i) (by positivity)
  · exact (mul_one _).le
  · exact mul_le_mul_of_nonneg_left (hd.row i) (by positivity)
  · exact mul_le_mul_of_nonneg_left (add_le_add (chain_row hd hw i) (chain_col hd hw i))
      (by positivity)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (edge_sum hb p i)) (by positivity)) (by positivity)
  exact mul_le_mul_of_nonneg_left (sum_bridge (rows d w hd) hw i) (by positivity)

theorem bound_D (hd : Regular d w) (ha : Budget μ (action β p h) K a) (hb : 0 ≤ β)
    (hh : |h| ≤ 1) (c : Fin N) (i : T) :
    Bound μ (fun σ => ∑ j, |D d w β p h c σ i j|) (secondCost β K) :=
  (Bound.sum (s := univ) (f := fun j σ => |D d w β p h c σ i j|)
    (a := entryCost d w β K p a i)
    fun j _ => (bound_entry hd ha hb hh c i j).absolute).mono (sum_entry hd ha hb i)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form
end
