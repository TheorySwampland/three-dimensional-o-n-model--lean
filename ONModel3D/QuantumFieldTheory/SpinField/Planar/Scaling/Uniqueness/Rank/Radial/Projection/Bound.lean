module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Table

/-!
# Uniform control of coefficients from scalar Gram entries

The coefficient sphere lives in a fixed finite-dimensional space.
At an orthonormal table every coefficient is bounded by the norm
of the combination. Compactness gives a common lower norm estimate
for all nearby tables.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection

open Set Submodule Module Filter Metric
open scoped Topology InnerProductSpace

variable {X κ : Type*} [TopologicalSpace X] [Fintype κ]
    {E : X → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    {p : X} {b : ∀ x, κ → E x}

theorem coefficient_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {v : κ → V} (hv : Orthonormal ℝ v) (c : κ → ℝ) :
    ‖c‖ ≤ ‖Fintype.linearCombination ℝ v c‖ := by
  classical
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  have he : ⟪v i,Fintype.linearCombination ℝ v c⟫_ℝ = c i := by
    rw [Fintype.linearCombination_apply,inner_sum]
    simp only [real_inner_smul_right,orthonormal_iff_ite.mp hv]
    simp
  rw [Real.norm_eq_abs,← he]
  exact (abs_real_inner_le_norm _ _).trans_eq (by rw [hv.norm_eq_one,one_mul])

theorem continuous_synthesis (hg : ∀ i j, Continuous (fun x => ⟪b x i,b x j⟫_ℝ)) :
    Continuous (fun q : X × (κ → ℝ) => ‖Fintype.linearCombination ℝ (b q.1) q.2‖) := by
  have h : Continuous (fun q : X × (κ → ℝ) => ‖Fintype.linearCombination ℝ (b q.1) q.2‖^2) := by
    simp only [← real_inner_self_eq_norm_sq,Fintype.linearCombination_apply,sum_inner,inner_sum,
      real_inner_smul_left,real_inner_smul_right]
    exact continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ =>
      ((continuous_apply j).comp continuous_snd).mul
        (((continuous_apply i).comp continuous_snd).mul ((hg i j).comp continuous_fst))
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _)] using h.sqrt

theorem coefficient_bound (hg : ∀ i j, Continuous (fun x => ⟪b x i,b x j⟫_ℝ))
    (hp : Orthonormal ℝ (b p)) :
    ∀ᶠ x in 𝓝 p, ∀ c : κ → ℝ, ‖c‖ ≤ 2 * ‖Fintype.linearCombination ℝ (b x) c‖ := by
  have h : ∀ᶠ x in 𝓝 p, ∀ c ∈ sphere (0 : κ → ℝ) 1,
      1/2 < ‖Fintype.linearCombination ℝ (b x) c‖ := by
    refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun c hc =>
      (continuous_synthesis hg).continuousAt.eventually (lt_mem_nhds ?_)
    rw [mem_sphere,dist_zero_right] at hc
    exact lt_of_lt_of_le (by rw [hc]; norm_num) (coefficient_le hp c)
  filter_upwards [h] with x hx
  intro c
  by_cases hc : c = 0
  · simp [hc]
  have hc' := norm_pos_iff.mpr hc
  have hu : ‖c‖⁻¹ • c ∈ sphere (0 : κ → ℝ) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc'),
      inv_mul_cancel₀ hc'.ne']
  have he := hx _ hu
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc'),
    lt_inv_mul_iff₀ hc'] at he
  linarith only [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection
end
