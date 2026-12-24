module

public import ONModel3D.StatisticalMechanics.Stiffness.Spin.Continuity
public import ONModel3D.StatisticalMechanics.Stiffness.Spin.SmallScale

/-! The extended density has the same relative modulus of continuity at every
small scale. Near zero momentum the coordinate moves apply. At larger momenta
the density is uniformly continuous on a compact set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spin

open Filter Set Real
open scoped Topology

variable {f : Momentum → ℝ} {B ε : ℝ}

/-- Away from zero momentum the modulus follows from compactness. -/
private theorem large_scale (h : Profile f B) (hε : 0 < ε) {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k l : Momentum, r ≤ momentumSq k → (∀ i, |k i| ≤ 1) → (∀ i, |l i| ≤ 1) →
      momentumSq (l - k) ≤ δ * momentumSq k → momentumSq k * |extend f l - extend f k| ≤ ε := by
  let K : Set Momentum := {k | (∀ i, |k i| ≤ 1) ∧ r / 4 ≤ momentumSq k}
  have hz : K ⊆ zone \ {0} := fun k hk => ⟨mem_zone_of_small hk.1,fun e => by
    have := hk.2
    rw [mem_singleton_iff.mp e] at this
    simp [momentumSq] at this
    linarith⟩
  have hc : Continuous momentumSq := by unfold momentumSq; fun_prop
  have hK : IsCompact K := by
    refine isCompact_Icc.of_isClosed_subset ?_ (hz.trans sdiff_subset)
    have he : K = (⋂ i, {k : Momentum | |k i| ≤ 1}) ∩ {k | r / 4 ≤ momentumSq k} := by
      ext k
      simp [K]
    rw [he]
    exact (isClosed_iInter fun i => isClosed_le (continuous_apply i).abs continuous_const).inter
      (isClosed_le continuous_const hc)
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous (h.extend_continuousOn.mono hz)) (ε / 3) (by positivity)
  refine ⟨min (1/4) (δ ^ 2 / 12),by positivity,fun k l hk hk1 hl1 hd => ?_⟩
  have hS := momentumSq_nonneg k
  have hS3 : momentumSq k ≤ 3 := by
    refine (Finset.sum_le_sum fun i _ => (sq_le_one_iff_abs_le_one _).mpr (hk1 i)).trans_eq ?_
    simp
  have hd1 := hd.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hS)
  have hd2 := hd.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hS)
  have hl : r / 4 ≤ momentumSq l := by
    have ht : momentumSq k ≤ 2 * momentumSq l + 2 * momentumSq (l - k) := by
      simp only [momentumSq,Finset.mul_sum,← Finset.sum_add_distrib,Pi.sub_apply]
      exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (2 * l i - k i)]
    linarith
  have hdist : dist l k < δ := by
    refine (dist_pi_lt_iff hδ).mpr fun i => ?_
    rw [Real.dist_eq]
    refine (abs_le_of_sq_le_sq ?_ (by positivity : 0 ≤ δ / 2)).trans_lt (by linarith)
    have h1 := (sq_le_momentumSq (l - k) i).trans hd2
    have h2 := mul_le_mul_of_nonneg_left hS3 (by positivity : 0 ≤ δ ^ 2 / 12)
    rw [Pi.sub_apply] at h1
    linarith
  have hv := hu l ⟨hl1,hl⟩ k ⟨hk1,by linarith⟩ hdist
  rw [Real.dist_eq] at hv
  calc
    _ ≤ 3 * (ε / 3) := mul_le_mul hS3 hv.le (abs_nonneg _) (by norm_num)
    _ = ε := by ring

/-- The extended density satisfies the regularity required of a spin symbol. -/
theorem Profile.scaleRegular (h : Profile f B) (hB : 0 ≤ B) :
    IsScaleRegular 1 fun k => (extend f k : ℂ) := by
  refine ⟨⟨3 * π ^ 2 * B,fun k hk h0 => ?_⟩,fun ε hε => ?_⟩
  · rw [pow_one,Complex.norm_real,Real.norm_of_nonneg (h.extend_nonneg k)]
    exact h.extend_bound hk h0
  have ht : Tendsto (fun θ : ℝ => ((1 + θ) ^ 6 - 1) * (36 * π ^ 2 * B)) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨θ,hθ,hθ1⟩ := ((ht.eventually_lt_const (half_pos hε)).and
    (Ioc_mem_nhdsGT zero_lt_one)).exists
  obtain ⟨δ,hδ,hlarge⟩ := large_scale h hε
    (by positivity : 0 < min (1/16) (ε / (2 * (192 * B + 1))))
  have hθ0 := hθ1.1
  refine ⟨min (θ ^ 4 / 12) δ,by positivity,fun k l h0 hk hl hd => ?_⟩
  have hS := momentumSq_nonneg k
  rw [pow_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rcases le_total (min (1/16) (ε / (2 * (192 * B + 1)))) (momentumSq k) with hr | hr
  · exact hlarge k l hr hk hl (hd.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hS))
  · refine (h.small_scale hB hθ1 h0 (hr.trans (min_le_left _ _))
      (hd.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hS))).trans ?_
    have h1 := hr.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spin
end
