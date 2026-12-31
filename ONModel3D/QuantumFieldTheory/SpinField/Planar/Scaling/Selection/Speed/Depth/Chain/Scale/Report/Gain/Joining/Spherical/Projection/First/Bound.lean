module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.First.Cut
import Mathlib.Tactic.Positivity

/-! Iterate the spectral lower and upper estimates separately.
Only the inverse on the smaller projection is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Reference Reference.Boundary Reference.Locality
open Filter Finset Real
open scoped Topology Classical

open scoped RealInnerProductSpace

namespace First

variable {H E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (j : E →ₗᵢ[ℝ] H) (M : Submodule ℝ H)


variable {T : H →L[ℝ] H} {L : E ≃L[ℝ] E} {n : ℕ} {a : ℝ}

theorem backward (ha : 0 ≤ a) (hT : ∀ x ∈ M, T x ∈ M)
    (ht : ∀ x ∈ M, ‖x‖ ≤ a * ‖T x‖) {x : H} (hx : x ∈ M) (n : ℕ) :
    ‖x‖ ≤ a^n * ‖(T^n) x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ a,pow_succ' T,mul_assoc,mul_apply_eq_comp]
    exact ih.trans (mul_le_mul_of_nonneg_left (ht _ (forward M hT hx n)) (by positivity))

theorem remainder_bound (ha : 0 ≤ a) (hT : ∀ x ∈ M, T x ∈ M)
    (ht : ∀ x ∈ M, ‖T x‖ ≤ a * ‖x‖) {x : H} (hx : x ∈ M) (n : ℕ) :
    ‖(T^n) x‖ ≤ a^n * ‖x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' a,pow_succ' T,mul_assoc,mul_apply_eq_comp]
    exact (ht _ (forward M hT hx n)).trans (mul_le_mul_of_nonneg_left ih ha)

theorem inverse [FiniteDimensional ℝ E] (ha : 0 ≤ a) (hT : ∀ x ∈ M, T x ∈ M)
    (ht : ∀ x ∈ M, ‖x‖ ≤ a * ‖T x‖) (h : ∀ x, j (L x) = (T^n) (j x)) :
    ∃ R : cut j M ≃L[ℝ] cut j M,
      (∀ x, (R x).val = L x.val) ∧ ‖R.symm.toContinuousLinearMap‖ ≤ a^n := by
  have hh := retained j M hT h
  obtain ⟨hp,hq⟩ := Section.orthogonal_norm (cut j M)
  refine Section.restrict hh hp hq (by positivity : 0 ≤ a^n) ?_
  intro x
  let b := Section.orthogonal (cut j M)
  have hv : L.symm (b.push x) ∈ cut j M := by
    let A := cut j M
    have hL : ∀ y ∈ A, L y ∈ A := by
      intro y hy
      change j (L y) ∈ M
      rw [h]
      exact forward M hT hy n
    let F := L.toLinearEquiv.toLinearMap.restrict hL
    have hi : Function.Injective F := fun _ _ he => Subtype.ext
      (L.injective (congrArg Subtype.val he))
    obtain ⟨z,hz⟩ := LinearMap.injective_iff_surjective.mp hi x
    have he : L (b.push z) = b.push x := congrArg Subtype.val hz
    rw [← he,L.symm_apply_apply]
    exact z.property
  have he := backward M ha hT ht (show j (L.symm (b.push x)) ∈ M from hv) n
  rw [← h,L.apply_symm_apply,j.norm_map,j.norm_map] at he
  exact he

end First

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
