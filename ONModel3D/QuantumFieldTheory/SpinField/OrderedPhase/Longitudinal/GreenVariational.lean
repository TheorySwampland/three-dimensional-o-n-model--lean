module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.SourceEnergy
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Green
import Mathlib.Tactic.Linarith

/-! The variational upper bound in longitudinal-zero/block.md (1).
Every truncated heat potential is an admissible finite-support test.
Its pairing with the remainder of the heat series is nonnegative. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open StatisticalMechanics.PhaseDiagram.Infrared
open scoped InnerProductSpace

variable {N : ℕ+}

private theorem pair_comm (f g : Source N) : pair f g = pair g f := by
  let S := f.support ∪ g.support
  rw [pair_eq_sum f g (S := S) Finset.subset_union_left,
    pair_eq_sum g f (S := S) Finset.subset_union_right]
  exact Finset.sum_congr rfl fun _ _ => real_inner_comm _ _

private theorem pair_relocate_rev (a : Site) (f g : Source N) :
    pair (relocate a f) g = pair (relocate (-a) g) f := by
  rw [pair_comm (relocate (-a) g) f, pair_relocate a]
  congr 1
  funext x
  rw [relocate_apply, sub_neg_eq_add, add_comm]

private theorem pair_heat_expand (f g : Source N) :
    pair (heat f) g = (2 : ℝ)⁻¹ * pair f g + (12 : ℝ)⁻¹ *
      ∑ d : Fin 3, (pair (relocate (step d) f) g + pair (relocate (-step d) f) g) := by
  change pairLinear g (heat f) = _
  rw [heat_shift, map_add, map_smul, map_smul, map_sum]
  simp only [map_add, smul_eq_mul]
  rfl

theorem pair_heat_selfAdjoint (f g : Source N) :
    pair (heat f) g = pair f (heat g) := by
  rw [pair_comm f (heat g), pair_heat_expand, pair_heat_expand, pair_comm f g]
  congr 2
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [pair_relocate_rev (step d) f g, pair_relocate_rev (-step d) f g, neg_neg, add_comm]

private theorem pair_heat_pow_nonneg (n : ℕ) (f : Source N) :
    0 ≤ pair ((heat ^ n) f) f := by
  induction n using Nat.twoStepInduction generalizing f with
  | zero =>
    rw [pow_zero, one_apply_eq_self, pair_eq_sum f f (Finset.Subset.refl f.support)]
    exact Finset.sum_nonneg fun _ _ => real_inner_self_nonneg
  | one =>
    rw [pow_one]
    exact pair_heat_nonneg f
  | more n ih _ =>
    rw [pow_succ', mul_apply_eq_comp, pair_heat_selfAdjoint, pow_succ, mul_apply_eq_comp]
    exact ih (heat f)

private theorem pair_heat_powers_nonneg (m n : ℕ) (f : Source N) :
    0 ≤ pair ((heat ^ m) f) ((heat ^ n) f) := by
  induction n generalizing m with
  | zero =>
    rw [pow_zero, one_apply_eq_self]
    exact pair_heat_pow_nonneg m f
  | succ n ih =>
    rw [pow_succ' _ n, mul_apply_eq_comp, ← pair_heat_selfAdjoint]
    simpa only [pow_succ', mul_apply_eq_comp] using ih (m + 1)

theorem cost_potential_le_pair (n : ℕ) (f : Source N) :
    cost (potential n f) ≤ pair f (potential n f) := by
  have hr : 0 ≤ pair ((heat ^ n) f) (potential n f) := by
    rw [pair_comm]
    change 0 ≤ pairLinear ((heat ^ n) f) (potential n f)
    rw [potential, map_smul, smul_eq_mul, map_sum]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => pair_heat_powers_nonneg j n f)
  rw [cost, laplace_potential]
  change pairLinear (potential n f) (f - (heat ^ n) f) ≤ pairLinear (potential n f) f
  rw [map_sub]
  exact sub_le_self _ hr

theorem greenForm_le_of_pair {f : Source N} {C : ℝ}
    (h : ∀ g : Source N, 2 * pair f g - cost g ≤ C) : greenForm f ≤ C := by
  refine ciSup_le fun n => ?_
  change cost (potential n f) ≤ C
  linarith only [cost_potential_le_pair n f, h (potential n f)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
