module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.MeasureTheory.Function.L2Space

/-! The mean square of a conditional expectation given a continuous map is read from the
pairings with the continuous functions of that map. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far

open MeasureTheory Filter
open scoped ComplexConjugate ENNReal Topology

variable {Ω Y : Type*} [mΩ : MeasurableSpace Ω] [TopologicalSpace Y] [NormalSpace Y]
  [mY : MeasurableSpace Y] [BorelSpace Y] {μ : Measure Ω}

theorem norm_sq_toLp {f : Ω → ℂ} (hf : MemLp f 2 μ) : ‖hf.toLp f‖ ^ 2 = ∫ ω, ‖f ω‖ ^ 2 ∂μ := by
  have h1 : ((‖hf.toLp f‖ ^ 2 : ℝ) : ℂ) = ((∫ ω, ‖f ω‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    have h2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hf.toLp f)
    rw [L2.inner_def] at h2
    push_cast
    refine h2.symm.trans ?_
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (hf.coeFn_toLp.mono fun ω hω => ?_)
    dsimp only
    rw [hω, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  exact_mod_cast h1

theorem re_inner_toLp {f g : Ω → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (inner ℂ (hf.toLp f) (hg.toLp g)).re = ∫ ω, (f ω * conj (g ω)).re ∂μ := by
  have hi := L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)
  rw [L2.inner_def, show (∫ ω, inner ℂ (hf.toLp f ω) (hg.toLp g ω) ∂μ).re =
    ∫ ω, (inner ℂ (hf.toLp f ω) (hg.toLp g ω)).re ∂μ from (integral_re hi).symm]
  refine integral_congr_ae ((hf.coeFn_toLp.and hg.coeFn_toLp).mono fun ω hω => ?_)
  simp only [hω.1, hω.2, RCLike.inner_apply]
  simp [Complex.mul_re]
  ring

theorem condExp_le [IsProbabilityMeasure μ] {ρ : Ω → Y} [(μ.map ρ).WeaklyRegular] (hρ : Measurable ρ) {f : Ω → ℂ}
    (hf : MemLp f 2 μ) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ g : Y → ℂ, Continuous g → MemLp (g ∘ ρ) 2 μ →
      ∫ ω, (g (ρ ω) * conj (f ω)).re ∂μ ≤ K * √(∫ ω, ‖g (ρ ω)‖ ^ 2 ∂μ)) :
    ∫ ω, ‖(μ[f | mY.comap ρ]) ω‖ ^ 2 ∂μ ≤ K ^ 2 := by
  have hm : mY.comap ρ ≤ mΩ := hρ.comap_le
  set c := μ[f | mY.comap ρ] with hcdef
  have hc : MemLp c 2 μ := hf.condExp one_le_two
  set D := hf.toLp f
  set p := hc.toLp c
  have hp : (condExpL2 ℂ ℂ hm D : Lp ℂ 2 μ) = p :=
    Lp.ext ((hf.condExpL2_ae_eq_condExp hm).trans hc.coeFn_toLp.symm)
  -- the projection pairs with the function like with itself
  have hself : (inner ℂ p D).re = ‖p‖ ^ 2 := by
    have : Fact (mY.comap ρ ≤ mΩ) := ⟨hm⟩
    have h1 := inner_condExpL2_left_eq_right (𝕜 := ℂ) (E := ℂ) hm (f := D) (g := p)
    have h2 : (condExpL2 ℂ ℂ hm p : Lp ℂ 2 μ) = p := by
      have h3 := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (condExpL2 ℂ ℂ hm D)
      rw [hp] at h3
      exact (congrArg Subtype.val h3).trans hp
    rw [h2, hp] at h1
    have h4 : (inner ℂ p D).re = (inner ℂ D p).re := by
      rw [← inner_conj_symm]; exact Complex.conj_re _
    rw [h4, ← h1]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) p
  -- an approximation by a continuous function
  obtain ⟨u, hu, hcu⟩ := (stronglyMeasurable_condExp (μ := μ) (m := mY.comap ρ)
    (f := f)).exists_eq_measurable_comp
  have hu2 : MemLp u 2 (μ.map ρ) := by
    rw [memLp_map_measure_iff hu.aestronglyMeasurable hρ.aemeasurable, ← hcu]
    exact hc
  have key (ε : ℝ) (hε : 0 < ε) : ‖p‖ ^ 2 ≤ K * (‖p‖ + ε) + ε * ‖D‖ := by
    obtain ⟨g, hg, hg2⟩ := hu2.exists_boundedContinuous_eLpNorm_sub_le (by norm_num)
      (ENNReal.ofReal_pos.mpr hε).ne'
    have hgρ : MemLp (g ∘ ρ) 2 μ := hg2.comp_measurePreserving ⟨hρ, rfl⟩
    set V := hgρ.toLp _
    have hdist : ‖p - V‖ ≤ ε := by
      rw [← MemLp.toLp_sub hc hgρ, Lp.norm_toLp]
      refine ENNReal.toReal_le_of_le_ofReal hε.le ?_
      have h5 : c - g ∘ ρ = (u - (g : Y → ℂ)) ∘ ρ := by rw [hcdef, hcu]; rfl
      rw [h5, ← eLpNorm_map_measure (hu.aestronglyMeasurable.sub
        g.continuous.aestronglyMeasurable) hρ.aemeasurable]
      exact hg
    have h6 : (inner ℂ V D).re ≤ K * ‖V‖ := by
      have h7 := h g g.continuous hgρ
      rw [re_inner_toLp hgρ hf]
      refine h7.trans_eq ?_
      rw [show (∫ ω, ‖g (ρ ω)‖ ^ 2 ∂μ) = ‖V‖ ^ 2 from (norm_sq_toLp hgρ).symm,
        Real.sqrt_sq (norm_nonneg _)]
    have h8 : (inner ℂ (p - V) D).re ≤ ε * ‖D‖ :=
      (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right hdist (norm_nonneg _)))
    have h9 : ‖V‖ ≤ ‖p‖ + ε := by
      have := norm_sub_norm_le V p
      rw [norm_sub_rev] at this
      linarith
    rw [← hself, show p = V + (p - V) by abel, inner_add_left, Complex.add_re]
    exact add_le_add (h6.trans (by
      rw [show V + (p - V) = p by abel]; exact mul_le_mul_of_nonneg_left h9 hK)) h8
  have hlim : ‖p‖ ^ 2 ≤ K * ‖p‖ := by
    have ht : Tendsto (fun ε : ℝ => K * (‖p‖ + ε) + ε * ‖D‖) (𝓝[>] 0) (𝓝 (K * ‖p‖)) := by
      have : Tendsto (fun ε : ℝ => K * (‖p‖ + ε) + ε * ‖D‖) (𝓝 0) (𝓝 (K * (‖p‖ + 0) + 0 * ‖D‖)) :=
        Continuous.tendsto (by fun_prop) 0
      simpa using this.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)
  rw [show (∫ ω, ‖c ω‖ ^ 2 ∂μ) = ‖p‖ ^ 2 from (norm_sq_toLp hc).symm]
  have h0 := norm_nonneg p
  have : ‖p‖ ≤ K := by
    rcases h0.eq_or_lt with h1 | h1
    · rw [← h1]; exact hK
    · exact le_of_mul_le_mul_right (by rw [← sq]; exact hlim) h1
  exact pow_le_pow_left₀ h0 this 2

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far
end
