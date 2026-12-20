module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Ring.Idempotent

/-! Nested orthogonal projections for longitudinal-zero/sparse.md, lines 48–54
and 62–72. The overlap splits into two orthogonal terms at each cutoff.
Projecting a reading compresses its quadratic exponential bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open MeasureTheory
open scoped InnerProductSpace

variable {I : Type*} [Fintype I]
    {P P₀ Q K : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I}

structure IsProjection (P : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I) : Prop where
  symm : P.IsSymmetric
  idem : ∀ x, P (P x) = P x

namespace IsProjection

theorem isIdempotentElem (hP : IsProjection P) : IsIdempotentElem P :=
  LinearMap.ext hP.idem

theorem one_sub (hP : IsProjection P) : IsProjection (1 - P) :=
  ⟨LinearMap.IsSymmetric.one.sub hP.symm,
    fun x => DFunLike.congr_fun hP.isIdempotentElem.one_sub.eq x⟩

alias complementary := one_sub

theorem nested (hP : IsProjection P) (h₀ : IsProjection P₀)
    (hn : ∀ x, P (P₀ x) = P₀ x) (x : EuclideanSpace ℝ I) : P₀ (P x) = P₀ x := by
  apply ext_inner_right ℝ
  intro y
  rw [h₀.symm, hP.symm, hn, h₀.symm]

theorem sub (hP : IsProjection P) (h₀ : IsProjection P₀) (hn : ∀ x, P (P₀ x) = P₀ x) :
    IsProjection (P - P₀) := by
  have hd := h₀.isIdempotentElem.sub hP.isIdempotentElem
    (LinearMap.ext (hP.nested h₀ hn)) (LinearMap.ext hn)
  exact ⟨hP.symm.sub h₀.symm, fun x => DFunLike.congr_fun hd.eq x⟩

theorem inner_right (hP : IsProjection P) (x y : EuclideanSpace ℝ I) :
    ⟪P x, P y⟫_ℝ = ⟪x, P y⟫_ℝ := by
  rw [hP.symm, hP.idem]

theorem inner_left (hP : IsProjection P) (x y : EuclideanSpace ℝ I) :
    ⟪P x, y⟫_ℝ = ⟪P x, P y⟫_ℝ :=
  (hP.symm x y).trans (hP.inner_right x y).symm

theorem inner_split (hP : IsProjection P) (x y : EuclideanSpace ℝ I) :
    ⟪x, y⟫_ℝ = ⟪P x, P y⟫_ℝ + ⟪(1 - P) x, (1 - P) y⟫_ℝ := by
  rw [← hP.inner_left, ← hP.one_sub.inner_left, LinearMap.sub_apply, one_apply_eq_self,
    inner_sub_left, add_comm, sub_add_cancel]

theorem norm_le (hP : IsProjection P) (x : EuclideanSpace ℝ I) : ‖P x‖ ≤ ‖x‖ := by
  have he := hP.inner_split x x
  simp only [real_inner_self_eq_norm_sq] at he
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq he.symm

theorem inner_split_sub (hP : IsProjection P) (h₀ : IsProjection P₀)
    (hn : ∀ x, P (P₀ x) = P₀ x) (x y : EuclideanSpace ℝ I) :
    ⟪P x, P y⟫_ℝ = ⟪P₀ x, P₀ y⟫_ℝ + ⟪(P - P₀) x, (P - P₀) y⟫_ℝ := by
  rw [← hP.inner_left, ← h₀.inner_left, ← (hP.sub h₀ hn).inner_left,
    LinearMap.sub_apply, inner_sub_left, add_comm, sub_add_cancel]

end IsProjection

theorem sub_comp_one_sub (h₀ : IsProjection P₀) (hn : ∀ x, P (P₀ x) = P₀ x) :
    (P - P₀).comp (1 - P₀) = P - P₀ := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, one_apply_eq_self, map_sub,
    hn, h₀.idem, sub_self, sub_zero]

omit [Fintype I] in
theorem one_sub_comp_one_sub (hn : ∀ x, P (P₀ x) = P₀ x) :
    (1 - P).comp (1 - P₀) = 1 - P := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, one_apply_eq_self, map_sub,
    hn, sub_self, sub_zero]

theorem mgf_compression_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → EuclideanSpace ℝ I} (hQ : Q.IsSymmetric)
    (hm : ∀ v : EuclideanSpace ℝ I, (∫ x, Real.exp ⟪v, Z x⟫_ℝ ∂μ) ≤
      Real.exp (⟪v, K v⟫_ℝ / 2)) (v : EuclideanSpace ℝ I) :
    (∫ x, Real.exp ⟪v, (Q ∘ Z) x⟫_ℝ ∂μ) ≤
      Real.exp (⟪v, (Q.comp (K.comp Q)) v⟫_ℝ / 2) := by
  simpa only [Function.comp_apply, LinearMap.comp_apply, hQ v] using hm (Q v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
