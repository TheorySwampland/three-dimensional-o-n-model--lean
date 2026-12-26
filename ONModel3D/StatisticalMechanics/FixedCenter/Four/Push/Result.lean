module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Push.Return
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site.Heap

/-! All real coordinates obey the same displacement bound. Axes outside the two planes are only contracted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Push

open Finset MeasureTheory Real
open Four.Stream (Graph)
open Moderate.Coupling (Distinct)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open PhaseDiagram
open LeeYang (prior)
open scoped ENNReal NNReal ComplexConjugate Topology

variable {N : ℕ+} {a b c d : Fin N} {δ C : ℝ}

variable (hd : Distinct a b c d)

variable (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
include hδ hδ'

theorem undo_other (θ : ℝ) (neg : Bool) (q : Spin N) {k : Fin N}
    (ha : k ≠ a) (hb : k ≠ b) (hc : k ≠ c) (hd' : k ≠ d) :
    (undo hd θ δ neg q).val k = √(1-δ) * q.val k := by
  rw [undo, rotate_other _ _ _ ha hb hc hd', other hd hδ hδ' _ _ ha hb,
    rotate_other _ _ _ ha hb hc hd']

variable (hC : 1 ≤ C) (hsmall : δ*C^2 ≤ 1)
include hC hsmall

theorem shrink_sub (q : Spin N) (k : Fin N) :
    |√(1-δ) * q.val k - q.val k| ≤ 1/C := by
  rw [← sub_one_mul, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Moderate.Site.abs_spin_le q k)).trans
    (factor_sub hδ hδ' hC hsmall)

theorem bump_sub (neg : Bool) (q : Spin N) (hr : ‖coord a b q‖ ≤ 1/C) (k : Fin N) :
    |(bump hd δ neg q).val k - q.val k| ≤ 4/C := by
  have hf := first_sub hd hδ hδ' hC hsmall neg q hr
  by_cases ha : k = a
  · subst k
    exact (fst_sub_le _ _ _ _).trans hf
  by_cases hb : k = b
  · subst k
    exact (snd_sub_le _ _ _ _).trans hf
  rw [other hd hδ hδ' _ _ ha hb]
  exact (shrink_sub hδ hδ' hC hsmall q k).trans
    (div_le_div_of_nonneg_right (by norm_num) (zero_le_one.trans hC))

theorem undo_sub (θ : ℝ) (neg : Bool) (q : Spin N)
    (hr : ‖coord a b (rotate hd θ q)‖ ≤ 1/C) (k : Fin N) :
    |(undo hd θ δ neg q).val k - q.val k| ≤ 8/C := by
  have hf := undo_first_sub hd hδ hδ' hC hsmall θ neg q hr
  have hs := undo_second_sub hd hδ hδ' hC hsmall θ neg q hr
  by_cases ha : k = a
  · subst k
    exact (fst_sub_le _ _ _ _).trans hf
  by_cases hb : k = b
  · subst k
    exact (snd_sub_le _ _ _ _).trans hf
  by_cases hc : k = c
  · subst k
    exact (fst_sub_le _ _ _ _).trans hs
  by_cases hh : k = d
  · subst k
    exact (snd_sub_le _ _ _ _).trans hs
  rw [undo_other hd hδ hδ' _ _ _ ha hb hc hh]
  exact (shrink_sub hδ hδ' hC hsmall q k).trans
    (div_le_div_of_nonneg_right (by norm_num) (zero_le_one.trans hC))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Push
end
