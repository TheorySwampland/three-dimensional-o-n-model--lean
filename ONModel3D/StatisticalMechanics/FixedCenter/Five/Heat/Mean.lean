module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Posterior.Score
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Bregman
import Mathlib.Tactic.Linarith

/-! Marginal charges can be averaged on any ordered coupling, without measurably
selecting the coupling as a function of the Gaussian readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open MeasureTheory ProbabilityTheory Set Transport

variable {ι : Type} [Fintype ι] {d : ι → ℝ} {σ L k J : ℝ}
    {μ ν : Measure (ι → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {π ρ : Measure ((ι → ℝ) × (ι → ℝ))} {p q a b : (ι → ℝ) → ℝ}
    {Sp Sq : (ι → ℝ) → ι → ℝ} {c : ℝ → ℝ}
local notation "E" => (ι → ℝ)
local notation "P" => ((ι → ℝ) × (ι → ℝ))

theorem mean_post (ha : Integrable a μ) (hσ : 0 < σ) :
    Integrable (fun z => ∫ x, a x ∂post μ id σ z) (observed μ id σ) ∧
      (∫ z, ∫ x, a x ∂post μ id σ z ∂observed μ id σ) = ∫ x, a x ∂μ := by
  have hm := ha.aemeasurable
  have he (z : E) : (∫ x, a x ∂post μ id σ z) =
      ∫ x, hm.mk a x ∂post μ id σ z :=
    integral_congr_ae ((post_ac μ id σ z).ae_eq hm.ae_eq_mk)
  simp only [he, integral_congr_ae hm.ae_eq_mk]
  exact ⟨integrable_post_mean measurable_id hσ hm.measurable_mk (ha.congr hm.ae_eq_mk),
    integral_post_mean measurable_id hσ hm.measurable_mk (ha.congr hm.ae_eq_mk)⟩

omit [Fintype ι] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem integral_pair_sum (hπ : IsPlan μ ν π) (ha : Integrable a μ) (hb : Integrable b ν) :
    Integrable (fun u => a u.1 + b u.2) π ∧
      (∫ u, a u.1 + b u.2 ∂π) = (∫ x, a x ∂μ) + ∫ y, b y ∂ν := by
  refine ⟨(hπ.integrable_fst ha).add (hπ.integrable_snd hb), ?_⟩
  rw [integral_add (hπ.integrable_fst ha) (hπ.integrable_snd hb),
    hπ.integral_fst ha.aestronglyMeasurable, hπ.integral_snd hb.aestronglyMeasurable]

/-- Integrate a pointwise slope bound against a single ordered coupling. -/
theorem paired_slope (hp : HasDensity (Icc 0 d) p μ) (hq : HasDensity (Icc 0 d) q ν)
    (hSp : ContinuousOn Sp (Icc 0 d)) (hSq : ContinuousOn Sq (Icc 0 d))
    (ha : ContinuousOn a (Icc 0 d)) (hb : ContinuousOn b (Icc 0 d))
    (v : E) (T : ℝ)
    (hub : ∀ x ∈ Icc 0 d, ∀ y ∈ Icc 0 d, y ≤ x →
      ∑ i, v i * (Sp x i - Sq y i) ≤ T + a x + b y)
    (hπ : IsPlan μ ν π) (hord : ∀ᵐ u ∂π, u.2 ≤ u.1) :
    ∑ i, v i * ((∫ x, Sp x i ∂μ) - ∫ y, Sq y i ∂ν) ≤
      T + (∫ x, a x ∂μ) + ∫ y, b y ∂ν := by
  have := hπ.probability
  have hi (i : ι) := integrable_on_box hp ((continuous_apply i).comp_continuousOn hSp)
  have hj (i : ι) := integrable_on_box hq ((continuous_apply i).comp_continuousOn hSq)
  have hl (i : ι) : Integrable (fun u => v i * (Sp u.1 i - Sq u.2 i)) π :=
    ((hπ.integrable_fst (hi i)).sub (hπ.integrable_snd (hj i))).const_mul _
  obtain ⟨hahb, he⟩ := integral_pair_sum hπ (integrable_on_box hp ha) (integrable_on_box hq hb)
  have h :
      (∫ u, ∑ i, v i * (Sp u.1 i - Sq u.2 i) ∂π) ≤ ∫ u, T + (a u.1 + b u.2) ∂π := by
    refine integral_mono_ae (integrable_finsetSum _ fun i _ => hl i)
      ((integrable_const T).add hahb) ?_
    filter_upwards [hπ.ae_prod (hp.ae_mem measurableSet_Icc) (hq.ae_mem measurableSet_Icc),
      hord] with u hu ho
    exact (hub _ hu.1 _ hu.2 ho).trans_eq (add_assoc _ _ _)
  rw [integral_finsetSum _ fun i _ => hl i, integral_add (integrable_const T) hahb, he,
    integral_const, probReal_univ, one_smul, ← add_assoc] at h
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [integral_const_mul, integral_sub (hπ.integrable_fst (hi i)) (hπ.integrable_snd (hj i)),
    hπ.integral_fst (hi i).aestronglyMeasurable, hπ.integral_snd (hj i).aestronglyMeasurable]
  rfl

/-- The logarithmic slope budget of the original box, charged separately to the two
marginals. Only the sum of their means is constrained. -/
structure SlopeBound (d : E) (Sp Sq : E → E) (L k : ℝ) (a b : E → ℝ) : Prop where
  nonneg : 0 ≤ k
  left : ContinuousOn a (Icc 0 d)
  right : ContinuousOn b (Icc 0 d)
  bound : ∀ x ∈ Icc 0 d, ∀ y ∈ Icc 0 d, y ≤ x → ∀ v ∈ Icc (0 : E) (fun _ => L),
    (∑ i, v i * (Sp x i - Sq y i)) ≤ k * (∑ i, (v i)^2) + a x + b y

variable [DecidableEq ι]

/-- The same marginal charges control the score against the optimal velocity at
ordered readings. The score comparison accounts for both faces of every interval. -/
theorem score_pairing (hd : ∀ i, 0 < d i) (hp : HasDensity (Icc 0 d) p μ)
    (hq : HasDensity (Icc 0 d) q ν) (hSp : LogSlope d p Sp) (hSq : LogSlope d q Sq)
    (hc : RegularCost c L) (hB : SlopeBound d Sp Sq L k a b) (hσ : 0 < σ)
    (u : P) (hu : u.2 ≤ u.1)
    (hρ : IsPlan (post μ id σ u.1) (post ν id σ u.2) ρ) (ho : ∀ᵐ z ∂ρ, z.2 ≤ z.1) :
    ∑ i, speed c u i * (score μ σ u.1 i - score ν σ u.2 i) ≤
      2 * k * cost c u + ((∫ x, a x ∂post μ id σ u.1) + ∫ y, b y ∂post ν id σ u.2) := by
  have := probability_post μ measurable_id hσ u.1
  have := probability_post ν measurable_id hσ u.2
  have hv := hc.speed_mem hu
  have h := paired_slope (hasDensity_post hp hσ u.1) (hasDensity_post hq hσ u.2)
    hSp.cont hSq.cont hB.left hB.right (speed c u) (k * ∑ i, (speed c u i)^2)
    (fun x hx y hy hxy => hB.bound x hx y hy hxy _ hv) hρ ho
  refine le_trans ?_ (le_trans h ?_)
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (score_le hd hp hq hSp hSq hσ _ _ _ hρ ho i) (hv.1 i)
  · linarith only [mul_le_mul_of_nonneg_left (hc.speed_sq_le u) hB.nonneg]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
