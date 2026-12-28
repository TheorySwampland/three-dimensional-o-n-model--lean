module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Cut
import Mathlib.Analysis.InnerProductSpace.Positive

/-! An invariant closed subspace on which a symmetric operator is
bounded below in norm is also stable under the inverse. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion

open Critical QFTInfra.Foundation QFTInfra.CFT
open Filter Insertion.Radial
open scoped Topology RealInnerProductSpace NNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem onto (A : H →L[ℝ] H) (hs : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫)
    {E : Submodule ℝ H} (he : IsClosed (E : Set H))
    (hi : ∀ x ∈ E, A x ∈ E) {a : ℝ} (ha : 0 < a)
    (hl : ∀ x ∈ E, a * ‖x‖ ≤ ‖A x‖) {x : H} (hx : x ∈ E) :
    ∃ y ∈ E, A y = x := by
  let : CompleteSpace E := he.completeSpace_coe
  let B : E →L[ℝ] E := A.restrict hi
  let c : ℝ≥0 := ⟨a ^ 2, sq_nonneg _⟩
  have hc : 0 < c := sq_pos_of_pos ha
  have hu : IsUnit (B * B) := by
    apply ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _ hc
    intro y
    change ‖y.val‖ ^ 2 * a ^ 2 ≤ ‖⟪A (A y.val), y.val⟫‖
    rw [hs, real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _),
      mul_comm, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (hl _ y.property) 2
  obtain ⟨y, hy⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp hu).2 ⟨x, hx⟩
  exact ⟨(B y).val, (B y).property, congrArg Subtype.val hy⟩

omit [CompleteSpace H] in
theorem one_to_one (A : H →L[ℝ] H) {E : Submodule ℝ H} {a : ℝ} (ha : 0 < a)
    (hl : ∀ x ∈ E, a * ‖x‖ ≤ ‖A x‖) {x y : H} (hx : x ∈ E) (hy : y ∈ E)
    (h : A x = A y) : x = y := by
  have hh := hl (x - y) (E.sub_mem hx hy)
  rw [map_sub, h, sub_self, norm_zero] at hh
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hh ha) (norm_nonneg _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion
end
