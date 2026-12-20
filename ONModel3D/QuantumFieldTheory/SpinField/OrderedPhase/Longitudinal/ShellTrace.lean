module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.ProjectedMoment
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! The single-step trace bound in longitudinal-zero/block.md (2), e34e27c.
The two cross traces agree. The diagonal square on the removed subspace has
nonnegative trace, so twice the contribution of that subspace suffices. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open scoped InnerProductSpace

variable {I : Type*} [Fintype I]
    {K P₀ P B D : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I} {L : ℝ}

private theorem trace_sq_nonneg (h : B.IsSymmetric) :
    0 ≤ LinearMap.trace ℝ (EuclideanSpace ℝ I) (B.comp B) := by
  rw [trace_square h]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem trace_corner_square (hD : IsProjection D)
    (B : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I) :
    LinearMap.trace ℝ (EuclideanSpace ℝ I)
        ((D.comp (B.comp D)).comp (D.comp (B.comp D))) =
      LinearMap.trace ℝ (EuclideanSpace ℝ I) ((B.comp D).comp (B.comp D)) := by
  let U := B.comp D
  have hu : U.comp D = U := by
    apply LinearMap.ext
    intro x
    simp only [U, LinearMap.comp_apply, hD.idem]
  change LinearMap.trace ℝ _ ((D.comp U).comp (D.comp U)) = LinearMap.trace ℝ _ (U.comp U)
  rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc U D U, hu,
    LinearMap.trace_comp_comm', LinearMap.comp_assoc, hu]

private theorem cost_remove (hB : B.IsSymmetric) (hD : IsProjection D) :
    LinearMap.trace ℝ (EuclideanSpace ℝ I) (B.comp B) ≤
      cost B D + 2 * LinearMap.trace ℝ (EuclideanSpace ℝ I) (D.comp (B.comp B)) := by
  have hpos := trace_sq_nonneg (compression_symmetric hB hD.symm)
  rw [trace_corner_square hD] at hpos
  have he : B.comp (1 - D) = B - B.comp D := by
    rw [LinearMap.comp_sub]
    rfl
  have hcross : LinearMap.trace ℝ (EuclideanSpace ℝ I) (B.comp (B.comp D)) =
      LinearMap.trace ℝ (EuclideanSpace ℝ I) (D.comp (B.comp B)) := by
    rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm']
  have hcross' := (LinearMap.trace_comp_comm' B (B.comp D)).trans hcross
  rw [cost, residual, trace_corner_square hD.one_sub, he]
  simp only [LinearMap.sub_comp, LinearMap.comp_sub, map_sub, hcross, hcross']
  linarith only [hpos]

theorem cost_step_trace (h : K.IsSymmetric) (h₀ : IsProjection P₀) (hP : IsProjection P)
    (hn : ∀ x, P (P₀ x) = P₀ x) :
    cost K P₀ ≤ cost K P + 2 * LinearMap.trace ℝ (EuclideanSpace ℝ I)
      ((P - P₀).comp ((residual K P₀).comp (residual K P₀))) := by
  have hl (x) : (1 - (P - P₀)) ((1 - P₀) x) = (1 - P) x := by
    simp only [LinearMap.sub_apply, one_apply_eq_self, map_sub, h₀.idem, hn]
    abel
  have hr (x) : (1 - P₀) ((1 - (P - P₀)) x) = (1 - P) x := by
    simp only [LinearMap.sub_apply, one_apply_eq_self, map_sub, h₀.idem, hP.nested h₀ hn]
    abel
  have he : residual (residual K P₀) (P - P₀) = residual K P := by
    apply LinearMap.ext
    intro x
    simp only [residual, LinearMap.comp_apply, hl, hr]
  simpa only [cost, he] using cost_remove (residual_symmetric h h₀) (hP.sub h₀ hn)

private theorem trace_band_le (hD : IsProjection D) (hB : B.IsSymmetric)
    (hp : ∀ x, 0 ≤ ⟪x, B x⟫_ℝ) (hu : ∀ x, ⟪x, B x⟫_ℝ ≤ L * ‖x‖^2) :
    LinearMap.trace ℝ (EuclideanSpace ℝ I) (D.comp (B.comp B)) ≤
      L^2 * LinearMap.trace ℝ (EuclideanSpace ℝ I) D := by
  have he : LinearMap.trace ℝ (EuclideanSpace ℝ I) (D.comp ((B.comp B).comp D)) =
      LinearMap.trace ℝ (EuclideanSpace ℝ I) (D.comp (B.comp B)) := by
    rw [← LinearMap.comp_assoc, LinearMap.trace_comp_cycle',
      show D.comp D = D from LinearMap.ext hD.idem]
  let b := EuclideanSpace.basisFun I ℝ
  rw [← he, LinearMap.trace_eq_sum_inner _ b, LinearMap.trace_eq_sum_inner D b, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [LinearMap.comp_apply, ← hD.symm, LinearMap.comp_apply,
    ← hD.inner_right (b i) (b i), real_inner_self_eq_norm_sq]
  exact square_bound hB hp hu (D (b i))

theorem cost_step_le (h : K.IsSymmetric) (hp : ∀ x, 0 ≤ ⟪x, K x⟫_ℝ)
    (h₀ : IsProjection P₀) (hP : IsProjection P) (hn : ∀ x, P (P₀ x) = P₀ x)
    (hu : ∀ x, ⟪x, residual K P₀ x⟫_ℝ ≤ L * ‖x‖^2) :
    cost K P₀ ≤ cost K P + 2 * L^2 * LinearMap.trace ℝ (EuclideanSpace ℝ I) P := by
  have htr : LinearMap.trace ℝ (EuclideanSpace ℝ I) (P - P₀) ≤
      LinearMap.trace ℝ (EuclideanSpace ℝ I) P := by
    have hn₀ := trace_sq_nonneg h₀.symm
    rw [show P₀.comp P₀ = P₀ from LinearMap.ext h₀.idem] at hn₀
    rw [map_sub]
    exact sub_le_self _ hn₀
  have hb := trace_band_le (hP.sub h₀ hn) (residual_symmetric h h₀)
    (compression_positive h₀.one_sub.symm hp) hu
  refine (cost_step_trace h h₀ hP hn).trans (add_le_add le_rfl ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left htr (sq_nonneg L)))
    zero_le_two

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
