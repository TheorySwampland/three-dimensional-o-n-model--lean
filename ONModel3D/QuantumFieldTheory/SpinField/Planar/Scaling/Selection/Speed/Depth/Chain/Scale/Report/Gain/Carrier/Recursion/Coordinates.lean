module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Edge
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Tactic.Positivity

/-! Change the coordinates of the recurrence. A constant rescaling of
the solution absorbs the norm of the inverse change of basis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion

open Filter Real
open scoped Topology Classical

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {M : ℕ → E →L[ℝ] E} {O : ℕ → E →L[ℝ] G} {γ : ℝ}

def inBasis (b : E ≃L[ℝ] F) (M : ℕ → E →L[ℝ] E) (l : ℕ) : F →L[ℝ] F :=
  b.toContinuousLinearMap.comp ((M l).comp b.symm.toContinuousLinearMap)

theorem inBasis_apply (b : E ≃L[ℝ] F) (M : ℕ → E →L[ℝ] E) (l : ℕ) (x : F) :
    inBasis b M l x = b (M l (b.symm x)) := rfl

private theorem pull_size (b : E ≃L[ℝ] F) {v : F} {t : ℝ} (h : ‖v‖ ≤ t) :
    ‖(‖b.symm.toContinuousLinearMap‖+1)⁻¹ • b.symm v‖ ≤ t := by
  rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity)]
  exact (b.symm.toContinuousLinearMap.le_opNorm v).trans
    (mul_le_mul (le_add_of_nonneg_right zero_le_one) h (norm_nonneg _) (by positivity))

private theorem pull_fix (b : E ≃L[ℝ] F) {v : ℤ → F} {n : ℤ}
    (h : v n = ∑' l : ℕ, inBasis b M l (v (n-1-l))) (c : ℝ) :
    c • b.symm (v n) = ∑' l : ℕ, M l (c • b.symm (v (n-1-l))) := by
  rw [h,ContinuousLinearEquiv.map_tsum,← tsum_const_smul'']
  exact tsum_congr fun l => by rw [inBasis_apply,ContinuousLinearEquiv.symm_apply_apply,map_smul]

theorem Rigid.inBasis (h : Rigid M γ) (b : E ≃L[ℝ] F) : Rigid (Recursion.inBasis b M) γ := by
  intro v hv hfix n
  let c := (‖b.symm.toContinuousLinearMap‖+1)⁻¹
  have he := h (fun j => c • b.symm (v j)) (fun j => pull_size b (hv j))
    (fun j => pull_fix b (hfix j) c) n
  exact b.symm.injective (smul_right_injective E (by unfold c; positivity : c ≠ 0) he)

theorem Visible.inBasis (h : Visible M O γ) (b : E ≃L[ℝ] F) :
    Visible (Recursion.inBasis b M) (fun l => (O l).comp b.symm.toContinuousLinearMap) γ := by
  intro v hv hfix hread
  let c := (‖b.symm.toContinuousLinearMap‖+1)⁻¹
  have he := h (fun j => c • b.symm (v j)) (fun j hj => pull_size b (hv j hj))
    (fun j hj => pull_fix b (hfix j hj) c) (fun j hj => by
      simp only [map_smul,tsum_const_smul'']
      exact (congrArg (c • ·) (hread j hj)).trans (smul_zero _))
  exact b.symm.injective ((smul_eq_zero.mp he).resolve_left (by unfold c; positivity) |>.trans
    (map_zero _).symm)

/-- With finite input dimension, convergence on the standard basis
gives convergence in operator norm. -/
theorem tendsto_of_columns {I σ : Type*} [Fintype I] {l : Filter σ}
    {A : σ → (I → ℝ) →L[ℝ] G} {B : (I → ℝ) →L[ℝ] G}
    (h : ∀ i, Tendsto (fun n => A n (Pi.single i 1)) l (𝓝 (B (Pi.single i 1)))) :
    Tendsto A l (𝓝 B) := by
  let b := Pi.basisFun ℝ I
  have hc : Continuous (b.constrL : (I → G) → (I → ℝ) →L[ℝ] G) := by
    refine continuous_clm_apply.mpr fun x => ?_
    simp only [Module.Basis.constrL_apply]
    exact continuous_finsetSum _ fun i _ => continuous_const.smul (continuous_apply i)
  have he (f : (I → ℝ) →L[ℝ] G) : b.constrL (fun i => f (Pi.single i 1)) = f := by
    refine ContinuousLinearMap.ext fun x => ?_
    rw [Module.Basis.constrL_apply]
    conv_rhs => rw [← b.sum_equivFun x,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl
  have ht := (hc.tendsto _).comp (tendsto_pi_nhds.mpr h)
  rw [he] at ht
  exact ht.congr fun n => he (A n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion
end
