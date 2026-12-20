module

public import ONModel3D.StatisticalMechanics.CenterKernel.Signal

/-! Squared cost of the two-layer signal, center-kernel/latent.md, line 63. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open PhaseDiagram

variable {N : ℕ+} {β : ℝ} {D S T U V : Finset Site}

private theorem signal_cost {I : Finset LatticeBond} {f : LatticeBond → Site}
    (hf : ∀ e ∈ I, f e ∈ S) (hi : Set.InjOn f (I : Set LatticeBond)) (hβ : 0 ≤ β)
    (σ τ : SpinConfiguration N) :
    ‖signal I f β σ - signal I f β τ‖^2 ≤ β * distance S σ τ := by
  rw [PiLp.norm_sq_eq_of_L2, distance, Finset.mul_sum]
  simp only [signal, PiLp.sub_apply, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hβ]
  rw [Finset.sum_coe_sort I (fun e => β * ‖(σ (f e)).val - (τ (f e)).val‖ ^ 2)]
  refine Finset.sum_le_sum_of_injOn f hi ?_ (fun _ _ => le_rfl)
    (fun _ _ _ => mul_nonneg hβ (sq_nonneg _))
  exact Finset.image_subset_iff.mpr hf

theorem Cut.signal_le (hc : Cut D S T U V) (hβ : 0 ≤ β) (σ τ : SpinConfiguration N) :
    ‖total D (bridges D U) β σ - total D (bridges D U) β τ‖^2 ≤
      2 * β * (distance S σ τ + distance T σ τ) := by
  rw [total, total, add_sub_add_comm, mul_assoc, mul_add β]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add
    (signal_cost hc.start hc.start_inj hβ σ τ) (signal_cost hc.finish hc.finish_inj hβ σ τ))
    zero_le_two)
  rw [← parallelogram_law_with_norm ℝ]
  exact le_add_of_nonneg_right (sq_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
end
