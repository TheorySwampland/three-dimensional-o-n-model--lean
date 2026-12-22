module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Average.Free

/-! Decompose every full word into the hit event and its complement, with both endpoints counted. The complement uses exactly the vacuum from the unconditioned free graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction

open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Capacity
open scoped Topology ComplexConjugate InnerProductSpace ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
variable (g : Bridge.Graph I E) (S : Finset I) (a b : I)

def visits (w : List I) := if ∀ x ∈ w, x ∉ S then 0 else ordinary g 1 a b w

def through := ∑' w, visits g S a b w

def misses := restrictedMass g S (vacuum g) a b / ENNReal.ofReal (vacuum g 1)

theorem through_add : through g S a b + misses g S a b = ENNReal.ofReal (response g 1 a b) := by
  have he : through g S a b = ∑' w, visits g S a b (a :: w) := by
    rw [through,tsum_list,visits,ordinary]
    simp only [ite_self,zero_add]
    refine Finset.sum_eq_single_of_mem a (Finset.mem_univ _) ?_
    intro i _ hi
    simp [visits,ordinary,hi]
  rw [he,misses,restrictedMass,div_eq_mul_inv,← ENNReal.tsum_mul_right,
    ← tsum_add,← ordinary_total _ zero_le_one,ordinary_cons_sum]
  refine tsum_congr fun w => ?_
  by_cases hh : ∀ i ∈ a :: w, i ∉ S
  · by_cases ht : finish a w = b
    · rw [visits,ite_eq_left hh,ite_eq_left ⟨ht,hh⟩,zero_add,ordinary,ite_eq_left ⟨rfl,ht⟩,
        div_eq_mul_inv,terminal]
    simp [visits,hh,ht,ordinary]
  rw [visits,ite_eq_right hh,ite_eq_right (not_and_of_not_right _ hh),zero_mul,add_zero]

theorem finite : through g S a b ≠ ⊤ ∧ misses g S a b ≠ ⊤ := by
  rw [← ENNReal.add_ne_top,through_add]
  exact ENNReal.ofReal_ne_top

theorem through_add_real :
    (through g S a b).toReal + (misses g S a b).toReal = response g 1 a b := by
  rw [← ENNReal.toReal_add (finite g S a b).1 (finite g S a b).2,through_add,
    ENNReal.toReal_ofReal (response_nonneg g _ _ _)]

theorem average_le (i : Fin 2) {x y : I} (hx : x ∉ S) (hy : y ∉ S) :
    (∫ ξ, 2 * covarianceMass g S ξ i x y ∂LeeYang.prior I 2) / vacuum g 1 ≤
      (misses g S x y).toReal := by
  rw [← ENNReal.ofReal_le_iff_le_toReal (finite g S x y).2,
    ENNReal.ofReal_div_of_pos (vacuum_pos g _)]
  exact ENNReal.div_le_div_right (covariance_le g S i hx hy) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction
end
