module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Near-vacuum readings of two nonnegative kernels control the norm of a local
operator on a heated vector. Everything here is measured before compression. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Pinch

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {Ω z : E} {P A : E →L[ℂ] E} {δ : ℝ}

/-- Error in one diagonal matrix element. -/
def Flat (Ω z : E) (δ : ℝ) (T : E →L[ℂ] E) : Prop :=
  ‖⟪z, T z⟫_ℂ - ⟪Ω, T Ω⟫_ℂ * ⟪z, z⟫_ℂ‖ ≤ δ ^ 2

private theorem square_norm (A : E →L[ℂ] E) (x : E) :
    ‖⟪x, (star A * A) x⟫_ℂ‖ = ‖A x‖ ^ 2 := by
  rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K, norm_pow]
  change ‖(‖A x‖ : ℂ)‖ ^ 2 = _
  rw [Complex.norm_real,norm_norm]

private theorem bound (hd : 0 < δ) (hz : ‖z‖ ≤ 1)
    (h : Flat Ω z δ (star A * A)) : ‖A z‖ ≤ ‖A Ω‖ + δ := by
  have he : ‖⟪Ω, (star A * A) Ω⟫_ℂ * ⟪z, z⟫_ℂ‖ ≤ ‖A Ω‖ ^ 2 := by
    rw [norm_mul,square_norm]
    apply mul_le_of_le_one_right (sq_nonneg _)
    exact (norm_inner_le_norm _ _).trans (by nlinarith [norm_nonneg z])
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [← square_norm]
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add h he).trans
    (by nlinarith [mul_nonneg (norm_nonneg (A Ω)) hd.le]))

private theorem complement (hΩ : ‖Ω‖ = 1) (hp : IsStarProjection P) (h : Flat Ω z δ P) :
    Flat Ω z δ (star (1 - P) * (1 - P)) := by
  have he : star (1 - P) * (1 - P) = 1 - P := by
    rw [hp.one_sub.isSelfAdjoint,hp.one_sub.isIdempotentElem.eq]
  have hi : ⟪Ω, Ω⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K,hΩ]; simp
  rw [Flat,he,sub_apply,one_apply_eq_self,inner_sub_right,sub_apply,one_apply_eq_self,
    inner_sub_right,hi,sub_mul,one_mul,sub_sub_sub_cancel_left,norm_sub_rev]
  exact h

/-- Transfer the bound from the reset and the reset square. -/
theorem estimate (hd : 0 < δ) (hΩ : ‖Ω‖ = 1) (hz : ‖z‖ ≤ 1)
    (hp : IsStarProjection P) (hr : ‖Ω - P Ω‖ ≤ δ) (hn : ‖A‖ ≤ 1)
    (h : Flat Ω z δ P) (h' : Flat Ω z δ (star (A * P) * (A * P))) :
    ‖A z‖ ≤ ‖A Ω‖ + 4 * δ := by
  have h₁ : ‖z - P z‖ ≤ ‖Ω - P Ω‖ + δ := bound hd hz (complement hΩ hp h)
  have h₂ : ‖A (P z)‖ ≤ ‖A (P Ω)‖ + δ := bound (A := A * P) hd hz h'
  have h₃ (x y : E) : ‖A x‖ ≤ ‖x - y‖ + ‖A y‖ := by
    refine (norm_le_norm_sub_add _ _).trans (add_le_add ?_ le_rfl)
    rw [← map_sub]
    exact (A.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hn)
  have h₄ := h₃ (P Ω) Ω
  rw [norm_sub_rev] at h₄
  linarith [h₃ z (P z)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Pinch
end
