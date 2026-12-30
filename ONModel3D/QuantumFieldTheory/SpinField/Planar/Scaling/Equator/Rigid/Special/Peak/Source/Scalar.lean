module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Rotation
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! A scalar at energy three is primary if its second lowering
vanishes. The first lowering may lie at the conserved vector bound,
so its divergence is tested before using adjointness. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source

open WallFilter
open scoped InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {E : ℝ → Submodule ℂ H} (L : Ladder E) {U : H}

private theorem scalar_commutator (hU : U ∈ E 3) (hM : ∀ i j, L.M 3 i j U = 0)
    (h₁ : ∀ i j, L.K (3 - 1) i (L.K 3 j U) = 0) (i j : Fin 3) :
    L.K 3 i (L.P (3 - 1) j (L.K 3 j U)) =
      (if i = j then (6 : ℝ) • L.K 3 i U else 0) - (2 : ℝ) • L.K 3 i U := by
  by_cases hij : i = j
  · subst j
    have ht := L.diag (L.lower hU i) i
    rw [sub_add_cancel, h₁, map_zero, zero_add] at ht
    rw [ht, ite_eq_left rfl]
    module
  have ht := L.off_diag hij (3 - 1) (L.K 3 j U)
  rw [sub_add_cancel, h₁, map_zero, L.turn_lower hU hij, hM, map_zero, zero_add] at ht
  rw [ht, ite_eq_right hij]

theorem scalar_primary (hU : U ∈ E 3) (hM : ∀ i j, L.M 3 i j U = 0)
    (h₁ : ∀ i j, L.K (3 - 1) i (L.K 3 j U) = 0) :
    ∀ i, L.K 3 i U = 0 := by
  let y := ∑ j, L.P (3 - 1) j (L.K 3 j U)
  have hy (i : Fin 3) : L.K 3 i y = 0 := by
    simp only [y, map_sum, scalar_commutator L hU hM h₁, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    module
  have hy₀ : y = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    change ⟪∑ j, L.P (3 - 1) j (L.K 3 j U), y⟫_ℂ = 0
    simp only [sum_inner, L.pair, hy, inner_zero_right, Finset.sum_const_zero]
  have hs : ∑ j, ‖L.K 3 j U‖ ^ 2 = 0 := by
    have ht : ⟪y,U⟫_ℝ = 0 := by rw [hy₀, inner_zero_left]
    simpa only [y, sum_inner, L.real_pair, real_inner_self_eq_norm_sq] using ht
  intro i
  have hi := Finset.single_le_sum (f := fun j => ‖L.K 3 j U‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [hs] at hi
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hi.antisymm (sq_nonneg _)))

theorem scalar_gradient_total (hU : U ∈ E 3) (hM : ∀ i j, L.M 3 i j U = 0)
    (h₁ : ∀ i j, L.K (3 - 1) i (L.K 3 j U) = 0) :
    ∑ i, ‖L.P 3 i U‖ ^ 2 = 18 * ‖U‖ ^ 2 := by
  rw [L.sum_norm hU]
  simp [scalar_primary L hU hM h₁]
  norm_num

theorem scalar_gradient_bound (hU : U ∈ E 3) (hM : ∀ i j, L.M 3 i j U = 0)
    (h₁ : ∀ i j, L.K (3 - 1) i (L.K 3 j U) = 0)
    {W : H} {i : Fin 3} (hW : L.P 3 i U = (-3 : ℝ) • W) :
    9 * ‖W‖ ^ 2 ≤ 18 * ‖U‖ ^ 2 := by
  rw [← scalar_gradient_total L hU hM h₁]
  have hi := Finset.single_le_sum (f := fun j => ‖L.P 3 j U‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [hW, norm_smul, Real.norm_eq_abs, mul_pow] at hi
  norm_num at hi
  exact hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source
