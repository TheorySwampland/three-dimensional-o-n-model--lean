module

public import ONModel3D.StatisticalMechanics.Cylinder.Cyclic.Passage
import Mathlib.Tactic

/-! Bounding the product of difference costs by the retained total order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cyclic

open Finset MeasureTheory Filter
open scoped Topology Matrix

theorem cost {m : ℕ} (k : Fin m → ℕ) {p n : ℕ} {R : ℝ} (hR : R ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ j, 2 * (k j : ℝ) / p ≤ R) (hn : n ≤ ∑ j, k j) :
    (∏ j, (2 * (k j : ℝ) / p) ^ (k j)) ≤ R ^ n := by
  refine le_trans ?_ (pow_le_pow_of_le_one hR.1 hR.2 hn)
  rw [← prod_pow_eq_pow_sum]
  exact prod_le_prod₀ (fun _ _ => by positivity)
    fun j _ => pow_le_pow_left₀ (by positivity) (h j) _

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cyclic
end
