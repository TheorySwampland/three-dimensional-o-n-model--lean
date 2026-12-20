module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Pairing
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Heat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite-support energy identities for longitudinal-zero/block.md, lines 3–22.
The full lattice energy counts one forward difference per site and direction.
The corresponding sums of neighbouring values give positivity of the lazy walk. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open StatisticalMechanics.PhaseDiagram.Infrared
open scoped InnerProductSpace

variable {N : ℕ+}

private theorem pair_sub_right (f g h : Source N) :
    pair f (g - h : Source N) = pair f g - pair f h := by
  simp only [pair, Finsupp.sum, Finsupp.sub_apply, inner_sub_right, Finset.sum_sub_distrib]

private theorem pair_add_right (f g h : Source N) :
    pair f (g + h : Source N) = pair f g + pair f h := by
  simp only [pair, Finsupp.sum, Finsupp.add_apply, inner_add_right, Finset.sum_add_distrib]

private theorem relocate_cancel (a : Site) (f : Source N) :
    relocate a (relocate (-a) f) = f := by
  ext x : 1
  simp only [relocate_apply, sub_neg_eq_add, sub_add_cancel]

private theorem pair_shift_right (a : Site) (f g : Source N) :
    pair f (relocate (-a) g) = pair (relocate a f) g := by
  rw [pair_relocate]
  have he : ⇑(relocate (-a) g) = fun x => g (a + x) := by
    funext x
    rw [relocate_apply, sub_neg_eq_add, add_comm]
  rw [he]

theorem cost_eq_sum_gradient_pair (g : Source N) :
    cost g = ∑ d : Fin 3,
      pair (relocate (-step d) g - g) (relocate (-step d) g - g : Source N) := by
  rw [cost, laplace, LinearMap.sum_apply, pair_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  change pair ((g - relocate (-step d) g) + (g - relocate (step d) g)) g = _
  rw [pair_sub_right, pair_shift_right (step d), map_sub, relocate_cancel]
  let H := pairLinear g
  change H ((g - relocate (-step d) g) + (g - relocate (step d) g)) =
    H (g - relocate (step d) g) - H (relocate (-step d) g - g)
  simp only [map_add, map_sub]
  ring

private theorem sum_sq_le_pair {I : Type*} [Fintype I] {a : I → Site}
    (ha : Function.Injective a) (f : Source N) :
    (∑ i, ‖f (a i)‖ ^ 2) ≤ pair f f := by
  let S := Finset.univ.image a ∪ f.support
  rw [pair_eq_sum f f (S := S) Finset.subset_union_right]
  simp only [real_inner_self_eq_norm_sq]
  calc
    _ = ∑ x ∈ Finset.univ.image a, ‖f x‖ ^ 2 := by rw [Finset.sum_image ha.injOn]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun _ _ _ => sq_nonneg _)

theorem sum_gradient_le_cost {I : Type*} [Fintype I] {a : I → Site}
    (ha : Function.Injective a) (g : Source N) :
    (∑ d : Fin 3, ∑ i : I, ‖g (a i + step d) - g (a i)‖ ^ 2) ≤ cost g := by
  rw [cost_eq_sum_gradient_pair]
  refine Finset.sum_le_sum fun d _ => ?_
  simpa only [Finsupp.sub_apply, relocate_apply, sub_neg_eq_add] using
    sum_sq_le_pair ha (relocate (-step d) g - g)

private theorem pair_self_nonneg (f : Source N) : 0 ≤ pair f f := by
  rw [pair_eq_sum f f (Finset.Subset.refl f.support)]
  exact Finset.sum_nonneg fun _ _ => real_inner_self_nonneg

private theorem pair_plus (a : Site) (g : Source N) :
    pair (relocate (-a) g + g) (relocate (-a) g + g : Source N) =
      pair (relocate a g + relocate (-a) g) g + 2 * pair g g := by
  rw [pair_add_right, pair_shift_right a, map_add, relocate_cancel]
  let H := pairLinear g
  change H (g + relocate a g) + H (relocate (-a) g + g) =
    H (relocate a g + relocate (-a) g) + 2 * H g
  simp only [map_add]
  ring

theorem pair_heat_nonneg (f : Source N) : 0 ≤ pair (heat f) f := by
  let H := pairLinear f
  have hplus (d : Fin 3) : 0 ≤ H (relocate (step d) f + relocate (-step d) f) + 2 * H f := by
    change 0 ≤ pair (relocate (step d) f + relocate (-step d) f) f + 2 * pair f f
    rw [← pair_plus]
    exact pair_self_nonneg _
  have hs := Finset.sum_nonneg (s := Finset.univ) fun d _ => hplus d
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hs
  rw [heat_shift]
  change 0 ≤ H ((2 : ℝ)⁻¹ • f + (12 : ℝ)⁻¹ •
    ∑ d : Fin 3, (relocate (step d) f + relocate (-step d) f))
  rw [map_add, map_smul, map_smul, map_sum, smul_eq_mul, smul_eq_mul]
  norm_num at hs ⊢
  linarith only [hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
