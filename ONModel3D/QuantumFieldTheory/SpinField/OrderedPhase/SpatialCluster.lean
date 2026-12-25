module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SpatialShift
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.ReflectedMoment
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardSample
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
import MaximalCorrelation.Bound

/-! Quantitative clustering of two real products of compactly supported
field evaluations. The same block estimate applies at every sufficiently
fine lattice spacing. The products and their squares use fixed lists of
tests, so their estimates pass to the given field limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation
  (IsLocalL2 IsReflectionPositiveState maximal_correlation_bound_explicit)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticePoint translationSite norm_latticePoint_translationSite_sub_le)
open scoped Topology

variable {N : ℕ+} {n m : ℕ} {ν : ProbabilityMeasure (SpinConfiguration N)} {μ : FieldLaw N}

def fluctuationProduct (v : SpinSpace N) (r : Scale) (f : Fin n → SpinTest N)
    (σ : SpinConfiguration N) : ℝ :=
  ∏ i, fluctuation v r σ (f i)

theorem continuous_fluctuationProduct (v : SpinSpace N) (r : Scale) (f : Fin n → SpinTest N) :
    Continuous (fluctuationProduct v r f) :=
  (continuous_product f).comp (continuous_fluctuation v r)

private theorem local_fluctuationProduct (ν : ProbabilityMeasure (SpinConfiguration N))
    (v : SpinSpace N) (r : Scale) (hr : 1 ≤ r.val) (f : Fin n → SpinTest N)
    {L : ℝ} {d : Site} {u : Point 2} (hd : ‖latticePoint r.val⁻¹ d - u‖ ≤ r.val⁻¹)
    (hf : ∀ i x, f i x ≠ 0 → ‖x - u‖ ≤ L) :
    IsLocalL2 ν.toMeasure
      (Metric.closedBall d (Critical.readingRadius ⟨r.val⁻¹,inv_pos.mpr r.property⟩ L))
      (fluctuationProduct v r f) := by
  have hc := continuous_fluctuationProduct v r f
  refine ⟨hc.measurable,hc.memLp_of_hasCompactSupport (.of_compactSpace _),?_⟩
  intro σ τ he
  refine Finset.prod_congr rfl fun i _ => dependsOn_fluctuation v r (f i) ?_
  intro x hx
  apply he
  refine Critical.site_near_center (b := ⟨r.val⁻¹,inv_pos.mpr r.property⟩)
    (inv_le_one_of_one_le₀ hr) hd ?_
  rw [← samplePoint_eq_latticePoint]
  exact hf i _ hx

theorem spatialCluster_at_scale (hr : IsReflectionPositiveState ν.toMeasure)
    (v : SpinSpace N) (r : Scale) (hR : 1 ≤ r.val) (f : Fin n → SpinTest N)
    (g : Fin m → SpinTest N) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ i x, f i x ≠ 0 → ‖x‖ ≤ L) (hg : ∀ j x, g j x ≠ 0 → ‖x‖ ≤ L)
    (u : Point 2) (hu : 8 * (L + 3) ≤ ‖u‖) :
    let F := fluctuationProduct v r f
    let G := fluctuationProduct v r (fun j => spatialShift (-u) (g j))
    |covariance F G ν.toMeasure| ≤ 600 * (L + 3) / ‖u‖ *
      Real.sqrt ((∫ σ, F σ ^ 2 ∂ν.toMeasure) * ∫ σ, G σ ^ 2 ∂ν.toMeasure) := by
  let b : Critical.Spacing := ⟨r.val⁻¹,inv_pos.mpr r.property⟩
  let d := translationSite b.val u
  let k := Critical.readingRadius b L
  have hb : b.val ≤ 1 := inv_le_one_of_one_le₀ hR
  have hd : ‖latticePoint b.val d - u‖ ≤ b.val :=
    norm_latticePoint_translationSite_sub_le b.property u
  have hzero : ‖latticePoint b.val 0 - (0 : Point 2)‖ ≤ b.val := by
    have hz : latticePoint b.val 0 = 0 := by ext; simp [latticePoint]
    simpa only [hz,sub_zero,norm_zero] using b.property.le
  have hF := local_fluctuationProduct ν v r hR f (L := L) hzero
    (fun i x hx => by rw [sub_zero]; exact hf i x hx)
  have hG := local_fluctuationProduct ν v r hR (fun j => spatialShift (-u) (g j))
    (L := L) hd (by
      intro j x hx
      rw [spatialShift_apply,← sub_eq_add_neg] at hx
      exact hg j _ hx)
  obtain ⟨hsep,hbound⟩ := Critical.reading_separation hb hL hd hu
  have h := maximal_correlation_bound_explicit (Spin N) ν.toMeasure hr 0 d k k
    (by simpa only [max_self] using hsep) _ _ hF hG
  rw [Real.sqrt_mul_self (by positivity : 0 ≤ 1 + (k : ℝ))] at h
  refine h.trans (mul_le_mul hbound (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) (by positivity))
  exact mul_le_mul (variance_le_expectation_sq hF.memLp.aestronglyMeasurable)
    (variance_le_expectation_sq hG.memLp.aestronglyMeasurable)
    (variance_nonneg _ _) (integral_nonneg fun _ => sq_nonneg _)

theorem covariance_fluctuationProduct (ν : ProbabilityMeasure (SpinConfiguration N))
    (v : SpinSpace N) (r : Scale) (f : Fin n → SpinTest N) (g : Fin m → SpinTest N) :
    covariance (fluctuationProduct v r f) (fluctuationProduct v r g) ν.toMeasure =
      mixedMoment (ν.map (fluctuation v r)) (Fin.append f g) -
        mixedMoment (ν.map (fluctuation v r)) f * mixedMoment (ν.map (fluctuation v r)) g := by
  rw [covariance_eq_sub
    ((continuous_fluctuationProduct v r f).memLp_of_hasCompactSupport (.of_compactSpace _))
    ((continuous_fluctuationProduct v r g).memLp_of_hasCompactSupport (.of_compactSpace _))]
  simp only [Pi.mul_apply,fluctuationProduct,mixedMoment_fluctuation,
    Fin.prod_univ_add,Fin.append_left,Fin.append_right]

theorem integral_fluctuationProduct_sq (ν : ProbabilityMeasure (SpinConfiguration N))
    (v : SpinSpace N) (r : Scale) (f : Fin n → SpinTest N) :
    (∫ σ, fluctuationProduct v r f σ ^ 2 ∂ν.toMeasure) =
      mixedMoment (ν.map (fluctuation v r)) (Fin.append f f) := by
  simp only [fluctuationProduct,mixedMoment_fluctuation,Fin.prod_univ_add,
    Fin.append_left,Fin.append_right,sq]

/-- The cluster estimate is homogeneous in the field, so every normalization is allowed. -/
theorem spatialCluster_limit_scaled {ι : Type} {l : Filter ι} [l.NeBot] {R : ι → Scale} {s : ι → ℝ}
    {v : SpinSpace N} (hr : IsReflectionPositiveState ν.toMeasure) (hR : Tendsto R l atTop)
    (hl : HasFieldLimit l (fun j => ν.map (fun σ => s j • fluctuation v (R j) σ)) μ)
    (f : Fin n → SpinTest N) (g : Fin m → SpinTest N) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ i x, f i x ≠ 0 → ‖x‖ ≤ L) (hg : ∀ j x, g j x ≠ 0 → ‖x‖ ≤ L)
    (u : Point 2) (hu : 8 * (L + 3) ≤ ‖u‖) :
    let g' := fun j => spatialShift (-u) (g j)
    |mixedMoment μ (Fin.append f g') - mixedMoment μ f * mixedMoment μ g'| ≤
      600 * (L + 3) / ‖u‖ * Real.sqrt
        (mixedMoment μ (Fin.append f f) * mixedMoment μ (Fin.append g' g')) := by
  let g' := fun j => spatialShift (-u) (g j)
  refine le_of_tendsto_of_tendsto (((hl.2 _ (Fin.append f g')).2.2.sub
    ((hl.2 _ f).2.2.mul (hl.2 _ g').2.2)).abs)
    (((hl.2 _ (Fin.append f f)).2.2.mul (hl.2 _ (Fin.append g' g')).2.2).sqrt.const_mul _) ?_
  filter_upwards [hR.eventually (eventually_ge_atTop (⟨1,zero_lt_one⟩ : Scale))] with j hj
  have h := spatialCluster_at_scale hr v (R j) hj f g hL hf hg u hu
  simp only [covariance_fluctuationProduct,integral_fluctuationProduct_sq] at h
  simp only [mixedMoment_smul_fluctuation]
  have hl (X Y Z : ℝ) : s j ^ (n + m) * X - s j ^ n * Y * (s j ^ m * Z) =
      s j ^ (n + m) * (X - Y * Z) := by ring
  have hr' (X Y : ℝ) : s j ^ (n + n) * X * (s j ^ (m + m) * Y) =
      (s j ^ (n + m)) ^ 2 * (X * Y) := by ring
  rw [hl,abs_mul,hr',Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem spatialCluster_limit {ι : Type} {l : Filter ι} [l.NeBot] {R : ι → Scale} {v : SpinSpace N}
    (hr : IsReflectionPositiveState ν.toMeasure) (hR : Tendsto R l atTop)
    (hl : HasFieldLimit l (fun j => ν.map (fluctuation v (R j))) μ)
    (f : Fin n → SpinTest N) (g : Fin m → SpinTest N) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ i x, f i x ≠ 0 → ‖x‖ ≤ L) (hg : ∀ j x, g j x ≠ 0 → ‖x‖ ≤ L)
    (u : Point 2) (hu : 8 * (L + 3) ≤ ‖u‖) :
    let g' := fun j => spatialShift (-u) (g j)
    |mixedMoment μ (Fin.append f g') - mixedMoment μ f * mixedMoment μ g'| ≤
      600 * (L + 3) / ‖u‖ * Real.sqrt
        (mixedMoment μ (Fin.append f f) * mixedMoment μ (Fin.append g' g')) :=
  spatialCluster_limit_scaled hr hR (fieldLimit_one_smul hl) f g hL hf hg u hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
