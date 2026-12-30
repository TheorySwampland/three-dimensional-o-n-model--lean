module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Riesz
import Mathlib.Tactic.Linarith

/-! A uniformly bounded family approximating a label after an injective
operator is weakly sufficient for membership in a closed subspace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Table

open Filter Set ContinuousLinearMap
open Thermal.Exclusion.Detection.Mixing (pull_dense)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {S : H →L[ℝ] H} {W : Submodule ℝ H} {x : H} {A D : ℝ}

theorem weak_mem (hs : Function.Injective S) (hw : IsClosed (W : Set H))
    (h : ∀ δ > (0:ℝ), δ < 1/128 → ∃ y ∈ W, ‖y‖ ≤ A ∧ ‖S (x-y)‖ ≤ D*δ) :
    x ∈ W := by
  rw [← hw.submodule_topologicalClosure_eq,← Submodule.orthogonal_orthogonal_eq_closure]
  refine (Submodule.mem_orthogonal _ _).mpr fun b hb => ?_
  have he : |⟪b,x⟫_ℝ| ≤ ‖b-b‖*(‖x‖+A) := by
    have hc : IsClosed {z : H | |⟪b,x⟫_ℝ| ≤ ‖b-z‖*(‖x‖+A)} :=
      isClosed_le continuous_const ((continuous_const.sub continuous_id).norm.mul continuous_const)
    refine closure_minimal ?_ hc (pull_dense hs b)
    rintro z ⟨v,rfl⟩
    let B := ‖b-adjoint S v‖*(‖x‖+A)
    have ht : Tendsto (fun δ : ℝ => B + ‖v‖ * (D*δ)) (𝓝[>] 0) (𝓝 B) := by
      have h₀ : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa only [mul_zero,add_zero] using ((h₀.const_mul D).const_mul ‖v‖).const_add B
    refine ge_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/128)] with δ hδ
    obtain ⟨y,hy,hy',hd⟩ := h _ hδ.1 hδ.2
    have hz : ⟪b,y⟫_ℝ = 0 := (Submodule.mem_orthogonal' _ _).mp hb _ hy
    have hv : ⟪b,x⟫_ℝ = ⟪b-adjoint S v,x-y⟫_ℝ + ⟪v,S (x-y)⟫_ℝ := by
      rw [inner_sub_left,adjoint_inner_left,sub_add_cancel,inner_sub_right,hz,sub_zero]
    rw [hv]
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add le_rfl hy')) (norm_nonneg _)))
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))))
  rw [sub_self,norm_zero,zero_mul] at he
  exact abs_nonpos_iff.mp he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Table
end
