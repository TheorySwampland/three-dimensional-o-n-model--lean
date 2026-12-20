module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.ClosedFace
public import OSReconstruction.Wightman.Reconstruction.WickRotation.SchwingerTemperedness

/-! The pure-time perturbation estimate of OSReconstruction's
SchwingerTemperedness in reduced coordinates (ModularPhysics
contributors, Apache-2.0). Flattening only reindexes the sup norm.
The spectral bound is uniform over the finite set of internal words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum

open OSReconstruction MeasureTheory QFTInfra.Foundation
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction
open scoped Topology ComplexConjugate

variable {N : ℕ+} {k : ℕ} {D : Reduced N}

def flatWick (q : Config 2 k) : Fin (k*3) → ℂ :=
  BHW.flattenCfg k 2 (fun j => wickRotatePoint (q j))

def wall (q : Config 2 k) : ℝ :=
  Metric.infDist (fun i => (flatWick q i).im) (osiiReducedForwardFlatCone 2 k)ᶜ

theorem flatWick_norm (q : Config 2 k) : ‖flatWick q‖ ≤ ‖q‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg q)).mpr
  intro i
  obtain ⟨⟨j,μ⟩,rfl⟩ := finProdFinEquiv.surjective i
  simpa only [flatWick,BHW.flattenCfg,Equiv.symm_apply_apply,wickRotatePoint_component_norm_eq]
    using (norm_le_pi_norm (q j) μ).trans (norm_le_pi_norm q j)

theorem timeGap_le_wall [NeZero k] (q : Config 2 k)
    (hq : section43QTime 2 k q ∈ section43TimeStrictPositiveRegion k) :
    osiiTimeBoundaryDistance k (osiiPositiveRealTimeEmbed (section43QTime 2 k q)) / 4 ≤ wall q := by
  have hn : (osiiReducedForwardFlatCone 2 k)ᶜ.Nonempty := by
    refine ⟨0,fun h => ?_⟩
    exact (lt_irrefl (0 : ℝ)) (h (0 : Fin k)).1
  apply (Metric.le_infDist hn).mpr
  intro w hw
  by_contra! hdist
  apply hw
  intro j
  apply (inOpenForwardCone_iff _).mpr
  apply inOpenForwardCone_of_perturbation (q j 0) (hq j)
  intro μ
  let y : Fin (k*3) → ℝ := fun i => (flatWick q i).im
  have he : y (finProdFinEquiv (j,μ)) = if μ = 0 then q j 0 else 0 := by
    simp only [y,flatWick,BHW.flattenCfg,Equiv.symm_apply_apply]
    by_cases hμ : μ = 0 <;> simp [wickRotatePoint,hμ]
  have ht : osiiTimeBoundaryDistance k (osiiPositiveRealTimeEmbed (section43QTime 2 k q)) ≤ q j 0 := by
    exact osiiTimeBoundaryDistance_le_re ((osiiPositiveRealTimeEmbed_mem_rightHalfPlane_iff _).mpr hq) j
  have hh : ‖w - y‖ < q j 0 / ((2 : ℕ) + 2 : ℝ) := by
    rw [← dist_eq_norm,dist_comm]
    norm_num
    exact hdist.trans_le (div_le_div_of_nonneg_right ht (by norm_num))
  rw [← he]
  exact (norm_le_pi_norm (w-y) (finProdFinEquiv (j,μ))).trans_lt hh

theorem flatWick_bound (D : Reduced N) (k : ℕ) :
    ∃ (C : ℝ) (p r : ℕ), 0 < C ∧ ∀ (l : Fin (k+1) → Fin N) (q : Config 2 k),
      section43QTime 2 k q ∈ section43TimeStrictPositiveRegion k →
      ‖(D.data k l).kernel (fun j => wickRotatePoint (q j))‖ ≤
        C * (1 + ‖q‖) ^ p * (1 + (wall q)⁻¹) ^ r := by
  choose C p r hC hg using fun l : Fin (k+1) → Fin N =>
    (D k l).toSpectralData.flatKernel_vladimirov_growth
  obtain ⟨C',hC'⟩ := Finite.exists_le C
  obtain ⟨p',hp'⟩ := Finite.exists_le p
  obtain ⟨r',hr'⟩ := Finite.exists_le r
  have hpos : 0 < C' := (hC (fun _ => 0)).trans_le (hC' _)
  refine ⟨C',p',r',hpos,fun l q hq => ?_⟩
  have ht : flatWick q ∈ osiiReducedForwardFlatDomain 2 k :=
    (osiiReducedForwardTube_iff_flattenCfg_mem _).mp
      (osiiReducedWickRotateConfig_mem_productForwardTube_of_strictPositive q hq)
  rw [data_kernel]
  apply (hg l (flatWick q) ht).trans
  change C l * (1 + ‖flatWick q‖) ^ p l * (1 + (wall q)⁻¹) ^ r l ≤ _
  have hw : 0 ≤ (wall q)⁻¹ := inv_nonneg.mpr Metric.infDist_nonneg
  have h1 : (1 + ‖flatWick q‖) ^ p l ≤ (1 + ‖q‖) ^ p' :=
    (pow_le_pow_left₀ (by positivity) (add_le_add_right (flatWick_norm q) 1) _).trans
      (pow_le_pow_right₀ (by simp) (hp' l))
  exact mul_le_mul (mul_le_mul (hC' l) h1 (by positivity) hpos.le)
    (pow_le_pow_right₀ (le_add_of_nonneg_right hw) (hr' l)) (by positivity) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum
end
