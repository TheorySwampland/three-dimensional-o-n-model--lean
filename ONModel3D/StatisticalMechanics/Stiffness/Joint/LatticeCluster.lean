module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.LatticeShift
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.LatticeSide
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardSample
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
import MaximalCorrelation.Bound

/-! Products of joint fields cluster. At every scale the covariance of two products
with separated supports is bounded by the ratio of the radius to the distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase
open QuantumFieldTheory.SpinField.Critical (Spacing readingRadius site_near_center
  reading_separation)
open QFTInfra.LatticeMaximalCorrelation
  (IsLocalL2 IsReflectionPositiveState maximal_correlation_bound_explicit)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticePoint translationSite norm_latticePoint_translationSite_sub_le)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N}

/-- A common radius for the supports of finitely many tests. -/
theorem exists_radius {ι : Type} [Finite ι] (v : ι → Test) (hv : ∀ i, Compact (v i)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ i b y, v i b y ≠ 0 → ‖y‖ ≤ L := by
  have hK : IsCompact (⋃ i, ⋃ b, tsupport (⇑(v i b))) :=
    isCompact_iUnion fun i => isCompact_iUnion fun b => (hv i b).isCompact
  obtain ⟨L,hL,h⟩ := hK.isBounded.exists_pos_norm_le
  exact ⟨L, hL.le, fun i b y hy => h y (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr
    ⟨b, subset_tsupport _ hy⟩⟩)⟩

/-- The mesh of a scale. -/
def mesh (r : Scale) : Spacing := ⟨r.val⁻¹, inv_pos.mpr r.property⟩

theorem mesh_le {r : Scale} (hr : 1 ≤ r.val) : (mesh r).val ≤ 1 := inv_le_one_of_one_le₀ hr

/-- The sites read by a test lie in a ball of the scaled radius. -/
theorem siteSupport_ball {r : Scale} (hr : 1 ≤ r.val) {w : Test} {L : ℝ}
    (hw : ∀ b y, w b y ≠ 0 → ‖y‖ ≤ L) :
    siteSupport r w ⊆ Metric.closedBall 0 (readingRadius (mesh r) (L+1)) := by
  have h0 : ‖latticePoint (mesh r).val 0 - (0 : Point 2)‖ ≤ (mesh r).val := by
    have hz : latticePoint (mesh r).val 0 = 0 := by
      ext
      simp [latticePoint]
    simpa only [hz, sub_zero, norm_zero] using (mesh r).property.le
  have h1 {x : Site} (hx : ‖samplePoint r x‖ ≤ L + 1) :
      x ∈ Metric.closedBall 0 (readingRadius (mesh r) (L+1) : ℝ) := by
    refine site_near_center (mesh_le hr) h0 ?_
    rw [sub_zero]
    rwa [samplePoint_eq_latticePoint] at hx
  rintro x (hx | hx)
  · exact h1 ((hw _ _ hx).trans (le_add_of_nonneg_right zero_le_one))
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
  rcases hi with hi | ⟨z,hz,rfl⟩
  · refine h1 ?_
    have h2 : samplePoint r x = bondPoint r i x - half r i := by
      rw [bondPoint, half, add_sub_cancel_right]
    rw [h2]
    exact (norm_sub_le _ _).trans (add_le_add (hw _ _ hi) (norm_half_le hr i))
  · refine h1 ?_
    have h2 : samplePoint r (z + Pi.single i 1) = bondPoint r i z + half r i := by
      have hp : r.val ≠ 0 := r.property.ne'
      rw [bondPoint, half, add_assoc, ← add_smul, samplePoint_add]
      congr 1
      funext j
      by_cases hj : j = i
      · subst hj
        simp only [samplePoint, Pi.single_eq_same, Int.cast_one, Pi.smul_apply, smul_eq_mul, mul_one]
        field_simp
        norm_num
      · simp [samplePoint, Pi.single_eq_of_ne hj]
    rw [h2]
    exact (norm_add_le _ _).trans (add_le_add (hw _ _ hz) (norm_half_le hr i))

/-- The covariance bound at one scale for two observables of a ball. -/
theorem abs_covariance_le (hr : IsReflectionPositiveState ν.toMeasure)
    (hs : IsTranslationInvariant ν) {r : Scale} (hr1 : 1 ≤ r.val) {R : ℝ} (hR : 0 ≤ R)
    {F G : C(SpinConfiguration N, ℝ)}
    (hF : DependsOn F (Metric.closedBall 0 (readingRadius (mesh r) R : ℝ)))
    (hG : DependsOn G (Metric.closedBall 0 (readingRadius (mesh r) R : ℝ)))
    {x : Point 2} (hx : 8 * (R + 3) ≤ ‖x‖) :
    |(∫ σ, F σ * G (fun z => σ (siteAt x r + z)) ∂ν.toMeasure) -
      (∫ σ, F σ ∂ν.toMeasure) * ∫ σ, G σ ∂ν.toMeasure| ≤ 600 * (R + 3) / ‖x‖ *
        Real.sqrt ((∫ σ, F σ ^ 2 ∂ν.toMeasure) * ∫ σ, G σ ^ 2 ∂ν.toMeasure) := by
  let a := siteAt x r
  let k := readingRadius (mesh r) R
  let H : C(SpinConfiguration N, ℝ) := G.comp ⟨fun σ z => σ (a + z), by fun_prop⟩
  have hl (A : C(SpinConfiguration N, ℝ)) (d : Site)
      (hA : DependsOn A (Metric.closedBall d (k : ℝ))) :
      IsLocalL2 ν.toMeasure (Metric.closedBall d (k : ℝ)) A :=
    ⟨A.continuous.measurable, A.continuous.memLp_of_hasCompactSupport (.of_compactSpace _), hA⟩
  have hH : DependsOn H (Metric.closedBall a (k : ℝ)) := fun σ τ h => hG fun z hz => h _ (by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
    rwa [add_sub_cancel_left, ← sub_zero z])
  have hi {A : SpinConfiguration N → ℝ} (hA : Continuous A) :
      (∫ σ, A (fun z => σ (a + z)) ∂ν.toMeasure) = ∫ σ, A σ ∂ν.toMeasure :=
    Ward.integral_shift hs a hA
  obtain ⟨hsep,hb⟩ := reading_separation (mesh_le hr1) hR
    (norm_latticePoint_translationSite_sub_le (mesh r).property x) hx
  have h := maximal_correlation_bound_explicit (Spin N) ν.toMeasure hr 0 a k k
    (by rw [max_self]; exact hsep) F H (hl F 0 hF) (hl H a hH)
  rw [Real.sqrt_mul_self (by positivity : 0 ≤ 1 + (k : ℝ)),
    covariance_eq_sub (hl F 0 hF).memLp (hl H a hH).memLp] at h
  have h1 : (∫ σ, H σ ∂ν.toMeasure) = ∫ σ, G σ ∂ν.toMeasure := hi G.continuous
  have h2 : (∫ σ, H σ ^ 2 ∂ν.toMeasure) = ∫ σ, G σ ^ 2 ∂ν.toMeasure := hi (G.continuous.pow 2)
  rw [h1] at h
  refine h.trans (mul_le_mul hb (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) (by positivity))
  rw [← h2]
  exact mul_le_mul (variance_le_expectation_sq F.continuous.aestronglyMeasurable)
    (variance_le_expectation_sq H.continuous.aestronglyMeasurable)
    (variance_nonneg _ _) (integral_nonneg fun _ => sq_nonneg _)

variable (hβ : 0 < β) (hν : IsPhase β ν) (hJ : HasCurrentMoments β ν T) (hT : T.adjoint = -T)
  (y : SpinSpace N) (U : Ultrafilter Scale) (hU : (U : Filter Scale) ≤ atTop)

theorem dependsOn_prod {ι : Type} (s : Finset ι) (v : ι → Test) {r : Scale} (hr : 1 ≤ r.val)
    {L : ℝ} (hL : ∀ i b y, v i b y ≠ 0 → ‖y‖ ≤ L) :
    DependsOn ((∏ i ∈ s, fieldMap hβ hν hJ y (v i)).val r)
      (Metric.closedBall 0 (readingRadius (mesh r) (L+1) : ℝ)) := by
  intro σ τ h
  rw [prod_apply, prod_apply]
  exact Finset.prod_congr rfl fun i _ => dependsOn_joint _ y r (v i) fun x hx =>
    h x (siteSupport_ball hr (hL i) hx)

include hT in
theorem mean_cluster (hr : IsReflectionPositiveState ν.toMeasure) {n k : ℕ} (v : Fin n → Test)
    (w : Fin k → Test) (hv : ∀ i, Compact (v i)) (hw : ∀ i, Compact (w i)) :
    Tendsto (fun x => mean U hU ((∏ i, fieldMap hβ hν hJ y (v i)) *
        ∏ j, fieldMap hβ hν hJ y (shift x (w j)))) (cocompact (Point 2))
      (𝓝 (mean U hU (∏ i, fieldMap hβ hν hJ y (v i)) *
        mean U hU (∏ j, fieldMap hβ hν hJ y (w j)))) := by
  obtain ⟨L,hL,hLv⟩ := exists_radius v hv
  obtain ⟨M,hM,hMw⟩ := exists_radius w hw
  let R := max L M + 1
  have hR : 0 ≤ R := add_nonneg (hL.trans (le_max_left _ _)) zero_le_one
  set A := ∏ i, fieldMap hβ hν hJ y (v i) with hA
  set B := ∏ j, fieldMap hβ hν hJ y (w j) with hB
  have hx (x : Point 2) (hx : 8 * (R + 3) ≤ ‖x‖) :
      |mean U hU (A * ∏ j, fieldMap hβ hν hJ y (shift x (w j))) - mean U hU A * mean U hU B| ≤
        600 * (R + 3) / ‖x‖ * Real.sqrt (mean U hU (A ^ 2) * mean U hU (B ^ 2)) := by
    have h1 : mean U hU (A * ∏ j, fieldMap hβ hν hJ y (shift x (w j))) =
        mean U hU (A * translateBy hν x B) := by
      refine (mean_eq_of_null U hU ?_).symm
      have h := prod_sub_mem Finset.univ fun j _ => translateBy_sub_mem hβ hν hJ hT y x (hw j)
      rw [← map_prod] at h
      exact mul_sub_mem (by rw [sub_self]; exact Ideal.zero_mem _) h
    rw [h1]
    refine le_of_tendsto_of_tendsto (((tendsto_mean U hU (A * translateBy hν x B)).sub
      ((tendsto_mean U hU A).mul (tendsto_mean U hU B))).abs)
      (((tendsto_mean U hU (A ^ 2)).mul (tendsto_mean U hU (B ^ 2))).sqrt.const_mul _) ?_
    filter_upwards [hU (eventually_ge_atTop (⟨1, zero_lt_one⟩ : Scale))] with r hr1
    exact abs_covariance_le hr hν.stationary hr1 hR
      (dependsOn_prod hβ hν hJ y _ v hr1 fun i b z hz => (hLv i b z hz).trans (le_max_left _ _))
      (dependsOn_prod hβ hν hJ y _ w hr1 fun i b z hz => (hMw i b z hz).trans (le_max_right _ _)) hx
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hn := tendsto_norm_cocompact_atTop (E := Point 2)
  have h0 := ((tendsto_const_nhds (x := 600 * (R + 3))).div_atTop hn).mul_const
    (Real.sqrt (mean U hU (A ^ 2) * mean U hU (B ^ 2)))
  rw [zero_mul] at h0
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [hn.eventually_ge_atTop (8 * (R + 3))] with x h
  exact hx x h

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
