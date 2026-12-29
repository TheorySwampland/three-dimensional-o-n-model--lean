module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Subspace

/-! # Norm bounds for sums on orthogonal projection ranges -/

public section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry

open ContinuousLinearMap
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem projection_inner {p : H →L[ℂ] H} (hp : IsStarProjection p) (x : H) :
    ⟪x,p x⟫_ℂ = (‖p x‖ : ℂ)^2 := by
  have h := p.adjoint_inner_left (p x) x
  rw [← star_eq_adjoint, hp.isSelfAdjoint.star_eq, ← mul_apply_eq_comp, hp.isIdempotentElem.eq] at h
  exact h.symm.trans (inner_self_eq_norm_sq_to_K _)

variable {ι : Type*}

private theorem projection_family (p : ι → H →L[ℂ] H) (hp : ∀ i, IsStarProjection (p i))
    (horth : ∀ i j, i ≠ j → p i * p j = 0) :
    OrthogonalFamily ℂ (fun i => (p i).range) (fun i => (p i).range.subtypeₗᵢ) := by
  intro i j hij x y
  change ⟪(x : H),(y : H)⟫_ℂ = 0
  obtain ⟨a,ha⟩ := x.property
  obtain ⟨b,hb⟩ := y.property
  change p i a = (x : H) at ha
  change p j b = (y : H) at hb
  rw [← ha, ← hb]
  have h := (p i).adjoint_inner_left (p j b) a
  rw [← star_eq_adjoint, (hp i).isSelfAdjoint.star_eq, ← mul_apply_eq_comp, horth i j hij,
    zero_apply, inner_zero_right] at h
  exact h

variable [Fintype ι]

theorem projection_sum_norm_sq (p : ι → H →L[ℂ] H) (hp : ∀ i, IsStarProjection (p i))
    (horth : ∀ i j, i ≠ j → p i * p j = 0) (hsum : ∑ i, p i = 1) (x : H) :
    ∑ i, ‖p i x‖^2 = ‖x‖^2 := by
  have hnorm := (projection_family p hp horth).norm_sum
    (fun i => ⟨p i x, ⟨x, rfl⟩⟩) Finset.univ
  change ‖∑ i, p i x‖^2 = ∑ i, ‖p i x‖^2 at hnorm
  rw [← sum_apply, hsum] at hnorm
  exact hnorm.symm

/-- Operators acting with the same norm bound on the projection ranges
retain that bound after summing their orthogonal blocks. -/
theorem projection_sum_mul_le (p : ι → H →L[ℂ] H) (hp : ∀ i, IsStarProjection (p i))
    (horth : ∀ i j, i ≠ j → p i * p j = 0) (hsum : ∑ i, p i = 1)
    (A : ι → H →L[ℂ] H) {C : ℝ} (hC : 0 ≤ C) (hA : ∀ i, ‖A i‖ ≤ C)
    (hcomm : ∀ i, Commute (p i) (A i)) : ‖∑ i, p i * A i‖ ≤ C := by
  apply opNorm_le_bound _ hC
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg x))).mp
  have hnorm := (projection_family p hp horth).norm_sum
    (fun i => ⟨p i (A i x), ⟨A i x, rfl⟩⟩) Finset.univ
  change ‖∑ i, p i (A i x)‖^2 = ∑ i, ‖p i (A i x)‖^2 at hnorm
  simp only [sum_apply, mul_apply_eq_comp]
  rw [hnorm, mul_pow, ← projection_sum_norm_sq p hp horth hsum x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mpr
  have he : p i (A i x) = A i (p i x) := DFunLike.congr_fun (hcomm i).eq x
  rw [he]
  exact (A i).le_of_opNorm_le (hA i) (p i x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry
end
