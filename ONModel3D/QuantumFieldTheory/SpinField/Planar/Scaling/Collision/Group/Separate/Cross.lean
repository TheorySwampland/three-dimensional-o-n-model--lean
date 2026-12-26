module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Graph.Reading
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Separation
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation.Neutral
import Mathlib.Tactic.Abel

/-!
# Extraction across a group with excess charge

The second copy in the crossing inequality starts in the vacuum.
After a crossing it carries the ordinary pair. The first copy retains
the full Fourier reading of all other labels, as needed in stress/ring.md.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group

open NonGaussian.Bridge Sector Arm
open StatisticalMechanics.PhaseDiagram XY XY.Current

variable {I E : Type} [Fintype I] [DecidableEq I]

private def expand (p : I → ℕ) : List I := (∑ i, Multiset.replicate (p i) i).toList

private theorem count_expand (p : I → ℕ) (i : I) : (expand p).count i = p i := by
  rw [expand, ← Multiset.coe_count, Multiset.coe_toList, Multiset.count_sum']
  simp only [Multiset.count_replicate, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem labels_expand (p : I → ℕ) : labels (expand p) = monomial evaluation p := by
  rw [← Replica.labels_count]
  simp only [count_expand]

private theorem legSum_expand (p : I → ℕ) (f : I → ℝ) :
    legSum (expand p) f = ∑ i, (p i : ℝ) * f i := by
  rw [legSum, Finset.sum_list_map_count]
  refine (Finset.sum_subset (Finset.subset_univ _) ?_).trans ?_
  · intro i _ hi
    rw [List.count_eq_zero.mpr (fun h => hi (List.mem_toFinset.mpr h)), zero_smul]
  · simp only [count_expand, nsmul_eq_mul]

private theorem length_expand (p : I → ℕ) : (expand p).length = total p := by
  have h := Multiset.sum_count_eq_card (m := (expand p : Multiset I))
    (fun i _ => Finset.mem_univ i)
  simpa only [Multiset.coe_count, count_expand, Multiset.coe_card, total] using h.symm

private theorem removal (p n : I → ℕ) (i j : I) :
    monomial evaluation (p + Pi.single i 1) / monomial evaluation (n + Pi.single j 1) *
      evaluation j / evaluation i = monomial evaluation p / monomial evaluation n := by
  rw [monomial_mul, monomial_mul, monomial_single, monomial_single, pow_one, pow_one]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div]
  abel

variable [Fintype E] (g : Graph I E) {p n a b : I → ℕ}

/-- The selection rule does not depend on the remaining radii. -/
theorem residual_unbalanced (h : total p ≠ total n) (q : I → ℝ) :
    residual g q p n = 0 := by
  have hz : tagged g q p n = 0 := Occupation.unbalanced g h q
  rw [Sector.residual, hz, zero_div]

/-- Extract a crossing and keep every unpaired label at its original
radius. In particular no division is needed at a zero radius. -/
theorem separate_at (q : I → ℝ) (h : total n < total p) :
    residual g q (p + a) (n + b) ≤ cross g q p n a b := by
  have hc : monomial evaluation (p + a) / monomial evaluation (n + b) / 1 =
      clusters (expand p) (expand n) (expand b) (expand a) := by
    simp only [clusters, labels_expand, monomial_mul, div_one]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div]
    abel
  have hh := fourier_crossing g (g.weaken_nonneg q) _ _ _ _ _ _ hc
    (by rwa [length_expand, length_expand])
  rw [fourier_one, mul_one] at hh
  simp only [legSum_expand, Finset.mul_sum, one_mul] at hh
  rw [residual_eq]
  refine (mul_le_mul_of_nonneg_left hh (mul_nonneg (ratePower_nonneg
    (fun i => Real.sqrt_nonneg (q i)) _) (ratePower_nonneg (fun i => Real.sqrt_nonneg (q i)) _))).trans_eq ?_
  rw [Finset.mul_sum, cross]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : p i = 0
  · simp only [hi, Nat.cast_zero, zero_mul, mul_zero]
  by_cases hj : b j = 0
  · simp only [hj, Nat.cast_zero, zero_mul, mul_zero]
  have hp : p + a = (p - Pi.single i 1 + a) + Pi.single i 1 := by
    rw [add_right_comm, restore_single hi]
  have hn : n + b = (n + (b - Pi.single j 1)) + Pi.single j 1 := by
    rw [add_assoc, restore_single hj]
  rw [hp, hn, removal, ratePower_add _ _ (Pi.single i 1), ratePower_add _ _ (Pi.single j 1),
    ratePower_single, ratePower_single, response, residual_eq]
  simp only [Function.comp_def]
  ring

theorem separate (h : total n < total p) :
    residual g 1 (p + a) (n + b) ≤ cross g 1 p n a b :=
  separate_at g 1 h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group
end
