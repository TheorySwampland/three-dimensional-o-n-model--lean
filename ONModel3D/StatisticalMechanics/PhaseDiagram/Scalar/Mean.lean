module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.MeanVariance
import ONModel3D.StatisticalMechanics.Ising.Sign
import ONModel3D.StatisticalMechanics.LayerChain.Root
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! The absolute two-point insertion error, continuity/scalar-phase
§5.2, equation (17). Positivity lets us include the translated cube
in a slightly larger one before averaging over translations. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open Filter MeasureTheory ProbabilityTheory
open QFTInfra.LatticeMaximalCorrelation (covariance_comp covariance_sq_le)
open scoped Topology

variable {μ : ProbabilityMeasure (SpinConfiguration 1)}

private noncomputable def pairAt (x y : Site) (σ : SpinConfiguration 1) :=
  (σ x).val 0 * (σ y).val 0

private theorem pair_mem (μ : ProbabilityMeasure (SpinConfiguration 1)) (x y : Site) :
    MemLp (pairAt x y) 2 μ.toMeasure := by
  have h : Continuous (pairAt x y) := by unfold pairAt; fun_prop
  exact h.memLp_of_hasCompactSupport (.of_compactSpace _)

private theorem shifted_pair (ht : IsTranslationInvariant μ)
    (B : C(SpinConfiguration 1, ℝ)) (z x y : Site) :
    covariance (fun σ => B (shift z σ)) (pairAt x y) μ.toMeasure =
      covariance (⇑B) (pairAt (x-z) (y-z)) μ.toMeasure := by
  have he : pairAt x y = pairAt (x-z) (y-z) ∘ shift z := by
    funext σ
    simp only [pairAt, Function.comp_apply, shift, add_sub_cancel]
  rw [he]
  exact covariance_comp (ht z) (B.continuous.memLp_of_hasCompactSupport (.of_compactSpace _))
    (pair_mem μ _ _)

private theorem mean_pair_le (μ : ProbabilityMeasure (SpinConfiguration 1))
    (B : C(SpinConfiguration 1, ℝ)) (r : ℕ) (x y : Site) :
    (∑ z ∈ box r, covariance (fun σ => B (shift z σ)) (pairAt x y) μ.toMeasure) /
      ((box r).card : ℝ) ≤ Real.sqrt (variance (testMean B r) μ.toMeasure) := by
  have hm : MemLp (testMean B r) 2 μ.toMeasure :=
    (continuous_testMean B r).memLp_of_hasCompactSupport (.of_compactSpace _)
  have hx (z) : MemLp (fun σ => B (shift z σ)) 2 μ.toMeasure :=
    (B.continuous.comp (continuous_shift z)).memLp_of_hasCompactSupport (.of_compactSpace _)
  have hp := pair_mem μ x y
  have hb : variance (pairAt x y) μ.toMeasure ≤ 1 := by
    have he (σ) : pairAt x y σ ∈ Set.Icc (-1 : ℝ) 1 := by
      apply abs_le.mp
      simp only [pairAt, abs_mul, Ising.abs_coordinate, one_mul, le_refl]
    simpa using variance_le_sq_of_bounded (ae_of_all _ he) hp.aemeasurable
  rw [← covariance_fun_sum_left' (s := box r) (X := fun z σ => B (shift z σ))
    (fun z _ => hx z) hp, ← covariance_fun_div_left]
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (variance_nonneg _ _)]
  exact (covariance_sq_le hm hp).trans (mul_le_of_le_one_right (variance_nonneg _ _) hb)

private theorem mean_block_le (ht : IsTranslationInvariant μ) (B : C(SpinConfiguration 1, ℝ))
    (hp : ∀ x y, 0 ≤ covariance (⇑B) (pairAt x y) μ.toMeasure) (l r : ℕ) :
    (∑ x ∈ box l, ∑ y ∈ box l, |covariance (⇑B) (pairAt x y) μ.toMeasure|) ≤
      ((box (l+r)).card : ℝ)^2 * Real.sqrt (variance (testMean B r) μ.toMeasure) := by
  let G (z x y : Site) := covariance (fun σ => B (shift z σ)) (pairAt x y) μ.toMeasure
  have hg (z x y) : 0 ≤ G z x y :=
    (hp (x-z) (y-z)).trans_eq (shifted_pair ht B z x y).symm
  have h (z : Site) (hz : z ∈ box r) :
      (∑ x ∈ box l, ∑ y ∈ box l, |covariance (⇑B) (pairAt x y) μ.toMeasure|) ≤
        ∑ x ∈ box (l+r), ∑ y ∈ box (l+r), G z x y := by
    have hs : move z (box l) ⊆ box (l+r) := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
      change z+y ∈ box (l+r)
      rw [Pressure.box_mem_iff] at hy hz ⊢
      intro i
      rw [Pi.add_apply]
      have := hy i
      have := hz i
      omega
    calc
      _ = ∑ x ∈ move z (box l), ∑ y ∈ move z (box l), G z x y := by
        simp only [move, Finset.sum_map, Equiv.coe_toEmbedding, Equiv.coe_addLeft,
          G, shifted_pair ht, add_sub_cancel_left, abs_of_nonneg (hp _ _)]
      _ ≤ _ := by
        refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs
          (fun x _ _ => Finset.sum_nonneg fun y _ => hg z x y))
        exact Finset.sum_le_sum fun x _ =>
          Finset.sum_le_sum_of_subset_of_nonneg hs fun y _ _ => hg z x y
  calc
    _ ≤ (∑ z ∈ box r, ∑ x ∈ box (l+r), ∑ y ∈ box (l+r), G z x y) / ((box r).card : ℝ) := by
      rw [le_div_iff₀ (by rw [Pressure.box_card]; positivity), mul_comm]
      simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum h
    _ ≤ ∑ _x ∈ box (l+r), ∑ _y ∈ box (l+r),
        Real.sqrt (variance (testMean B r) μ.toMeasure) := by
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.sum_comm, Finset.sum_div]
      exact Finset.sum_le_sum fun y _ => mean_pair_le μ B r x y
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, sq, mul_assoc]

theorem tendsto_mean_covariance (ht : IsTranslationInvariant μ) (B : C(SpinConfiguration 1, ℝ))
    (hc : Tendsto (fun z : Site => covariance (⇑B) (fun σ => B (shift z σ)) μ.toMeasure)
      cofinite (𝓝 0))
    (hp : ∀ x y : Site, 0 ≤ covariance (⇑B)
      (fun σ => (σ x).val 0 * (σ y).val 0) μ.toMeasure) :
    Tendsto (fun l => (∑ x ∈ box l, ∑ y ∈ box l,
      |covariance (⇑B) (fun σ => (σ x).val 0 * (σ y).val 0) μ.toMeasure|) /
        ((box l).card : ℝ)^2) atTop (𝓝 0) := by
  have hv := (tendsto_testMean_variance ht B hc).sqrt
  rw [Real.sqrt_zero] at hv
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨r,hr⟩ := (hv.eventually_lt_const hε).exists
  have hsize : Tendsto (fun l => ((box (l+r)).card : ℝ) / (box l).card) atTop (𝓝 1) := by
    have h := (LayerChain.tendsto_box_collar r).add_const 1
    rw [zero_add] at h
    refine h.congr fun l => ?_
    have hl : 0 < ((box l).card : ℝ) := by rw [Pressure.box_card]; positivity
    rw [sub_div, div_self hl.ne', sub_add_cancel]
  have hlim := (hsize.pow 2).mul_const (Real.sqrt (variance (testMean B r) μ.toMeasure))
  rw [one_pow, one_mul] at hlim
  filter_upwards [hlim.eventually_lt_const hr] with l hl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (sq_nonneg _))]
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right (mean_block_le ht B hp l r)
    (sq_nonneg _)) ?_
  rwa [mul_div_right_comm, ← div_pow]

theorem tendsto_mean (ht : IsTranslationInvariant μ) (B : C(SpinConfiguration 1, ℝ))
    (hc : Tendsto (fun z : Site => (∫ σ, B σ * B (shift z σ) ∂μ.toMeasure) -
      (∫ σ, B σ ∂μ.toMeasure) * ∫ σ, B (shift z σ) ∂μ.toMeasure) cofinite (𝓝 0))
    (hp : ∀ x y : Site, 0 ≤
      (∫ σ, B σ * ((σ x).val 0 * (σ y).val 0) ∂μ.toMeasure) -
      (∫ σ, B σ ∂μ.toMeasure) * ∫ σ, (σ x).val 0 * (σ y).val 0 ∂μ.toMeasure) :
    Tendsto (fun l => (∑ x ∈ box l, ∑ y ∈ box l,
      |(∫ σ, B σ * ((σ x).val 0 * (σ y).val 0) ∂μ.toMeasure) -
       (∫ σ, B σ ∂μ.toMeasure) * ∫ σ, (σ x).val 0 * (σ y).val 0 ∂μ.toMeasure|) /
        ((box l).card : ℝ)^2) atTop (𝓝 0) := by
  have hb : MemLp (⇑B) 2 μ.toMeasure :=
    B.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hshift (z : Site) : MemLp (fun σ => B (shift z σ)) 2 μ.toMeasure :=
    hb.comp_measurePreserving (ht z)
  have he (x y : Site) :
      covariance (⇑B) (fun σ => (σ x).val 0 * (σ y).val 0) μ.toMeasure =
      (∫ σ, B σ * ((σ x).val 0 * (σ y).val 0) ∂μ.toMeasure) -
      (∫ σ, B σ ∂μ.toMeasure) * ∫ σ, (σ x).val 0 * (σ y).val 0 ∂μ.toMeasure :=
    covariance_eq_sub hb (pair_mem μ x y)
  have ht' := tendsto_mean_covariance ht B
    (hc.congr fun z => (covariance_eq_sub hb (hshift z)).symm)
    (fun x y => (hp x y).trans_eq (he x y).symm)
  simpa only [he] using ht'

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
