module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Renew
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate

open Critical
open Uniqueness.Rank.Radial.Wall.Read (space)
open ContinuousLinearMap (adjoint)
open scoped Ring

variable {Q : FieldLaw 2} {Δ δ : ℝ} {W : Submodule ℝ (space Q Δ)}
  [FiniteDimensional ℝ W]

private theorem unit_of_small {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (C : E →L[ℝ] E) (h : ‖1-C‖ < 1) : IsUnit C := by
  simpa only [sub_sub_cancel] using IsUnit.one_sub_of_norm_lt_one (x := 1-C) h

/-- Invert a finite channel even in the zero-dimensional case. -/
theorem invert {C : W →L[ℝ] W} (h : ‖C - 1‖ ≤ 1/2) :
    IsUnit C ∧ ‖C⁻¹ʳ‖ ≤ 2 := by
  have h' : ‖1-C‖ ≤ 1/2 := by rwa [norm_sub_rev 1 C]
  let : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  have hu := unit_of_small C (h'.trans_lt (by norm_num : (1:ℝ)/2 < 1))
  refine ⟨hu,?_⟩
  have h₀ : ‖(1 : W →L[ℝ] W)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have ha : ‖(1-C)*C⁻¹ʳ‖ ≤ 1/2 * ‖C⁻¹ʳ‖ :=
    (norm_mul_le (1-C) C⁻¹ʳ).trans (mul_le_mul_of_nonneg_right h' (norm_nonneg C⁻¹ʳ))
  have hb : ‖C⁻¹ʳ‖ ≤ ‖1 + (1-C)*C⁻¹ʳ‖ := by
    rw [sub_mul,one_mul,Ring.mul_inverse_cancel _ hu,add_sub_cancel]
  linarith only [hb.trans (norm_add_le 1 ((1-C)*C⁻¹ʳ)),h₀,ha]

omit [FiniteDimensional ℝ W] in
theorem column_bound {f : W →L[ℝ] space Q Δ}
    (h : ‖f - W.subtypeL‖ ≤ 1) : ‖f‖ ≤ 2 := by
  have he := norm_add_le (f - W.subtypeL) W.subtypeL
  rw [sub_add_cancel] at he
  linarith only [he,h,W.norm_subtypeL_le]

theorem dual_bound {y : W →L[ℝ] space Q Δ}
    (h : ‖y - W.subtypeL‖ ≤ δ) (hδ : δ ≤ 1) :
    ‖adjoint y - W.orthogonalProjectionOnto‖ ≤ δ ∧ ‖adjoint y‖ ≤ 2 := by
  rw [← W.adjoint_subtypeL,← dist_eq_norm_sub (adjoint y),adjoint.isometry.dist_eq,
    dist_eq_norm_sub,adjoint.norm_map]
  exact ⟨h,column_bound (h.trans hδ)⟩

/-- A fixed inner preparation leaves room to vary the exterior test.
The extra margin in the estimate is used for nearby laws. -/
theorem gram {f : W →L[ℝ] space Q Δ} {g : space Q Δ →L[ℝ] W}
    (hp : W.orthogonalProjectionOnto.comp f = 1) (hf : ‖f‖ ≤ 2)
    (hg : ‖g - W.orthogonalProjectionOnto‖ ≤ 1/8) :
    ‖g.comp f - 1‖ ≤ 1/4 := by
  have he : g.comp f - 1 = (g - W.orthogonalProjectionOnto).comp f := by
    rw [← hp]
    rfl
  rw [he]
  refine ((g - W.orthogonalProjectionOnto).opNorm_comp_le f).trans ?_
  exact (mul_le_mul hg hf (norm_nonneg f) (by norm_num)).trans_eq (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate
end
