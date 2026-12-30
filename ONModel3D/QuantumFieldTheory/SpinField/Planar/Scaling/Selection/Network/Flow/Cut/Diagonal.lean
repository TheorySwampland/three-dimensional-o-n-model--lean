module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Approximation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! Diagonalizing a finite subspace gives a symmetric finite subtraction, with the same high bound as the orthogonal complement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut

open scoped InnerProductSpace

variable {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} {T : E →L[ℝ] E} {u : P → E} {q q₀ : ℝ} {S : P → Prop}
    {U : Submodule ℝ E} [U.HasOrthogonalProjection]
    (e : OrthonormalBasis (Fin m) ℝ U) {w : Fin m → ℝ}

theorem expansion_projection (he : ∀ i, T (e i).val = w i • (e i).val) :
    T.comp U.starProjection = expansion (fun i => (e i).val) w := by
  apply ContinuousLinearMap.ext
  intro x
  rw [ContinuousLinearMap.comp_apply,expansion_apply]
  have hx : U.starProjection x = ∑ i, ⟪(e i).val,x⟫_ℝ • (e i).val := by
    have h := congrArg U.subtype (e.sum_repr' (U.orthogonalProjectionOnto x))
    simp only [map_sum,map_smul,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] at h
    exact h.symm
  rw [hx,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,he,smul_smul,mul_comm]

theorem projection_remainder (ht : ∀ x ∈ Uᗮ, ‖T x‖ ≤ q₀*‖x‖) (hq : 0 ≤ q₀) :
    ‖T-T.comp U.starProjection‖ ≤ q₀ := by
  refine ContinuousLinearMap.opNorm_le_bound _ hq fun x => ?_
  have hx : ‖x-U.starProjection x‖ ≤ ‖x‖ := by
    rw [← U.starProjection_orthogonal_val]
    exact Uᗮ.norm_orthogonalProjectionOnto_apply_le x
  rw [_root_.sub_apply,ContinuousLinearMap.comp_apply,← map_sub]
  exact (ht _ (U.sub_starProjection_mem_orthogonal x)).trans (mul_le_mul_of_nonneg_left hx hq)

theorem removal_of_diagonal (he : ∀ i, T (e i).val = w i • (e i).val)
    (ht : ∀ x ∈ Uᗮ, ‖T x‖ ≤ q₀*‖x‖) (hq : 0 ≤ q₀) (hq' : q₀ < q)
    (ha : ∀ i, (e i).val ∈ closure (u '' {p | S p})) : Removal T u q S := by
  apply removal_of_closure (w := w) _ ha
  rw [← expansion_projection e he]
  exact (projection_remainder ht hq).trans_lt hq'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut
end
