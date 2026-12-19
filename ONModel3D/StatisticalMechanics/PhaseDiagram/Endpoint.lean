module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Maximal

/-! The two ends of the one-component magnetization interval. At each end
the homogeneous law exists, is unique and is pure in the full Gibbs set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open QFTModel.ONModel3D.StatisticalMechanics.Ising
open QFTModel.ONModel3D.Ising (spinEquiv spinEquiv_apply)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (BoxConfig boxExteriorSpin boxExteriorWeight boxExteriorExpectation boxExteriorWeight_eq_bonds
    boxBondTarget plusBoxBonds plusMagnetizationLimit boxExpectation localSpin)

variable {β : ℝ} {r : ℕ} {S : Finset Site} {ν μ : ProbabilityMeasure (SpinConfiguration 1)}

theorem stationary_siteProbe (ht : IsTranslationInvariant ν) (x : Site) :
    readings ν (siteProbe x) = magnetization ν 0 := by
  have he := integral_shift_siteProbe ν x 0
  rw [(translationInvariant_iff ν).mp ht x,add_zero] at he
  rw [magnetization_apply]
  exact he.symm

private def flip : SpinSpace 1 ≃ₗᵢ[ℝ] SpinSpace 1 := LinearIsometryEquiv.neg ℝ

private theorem flip_injective : Function.Injective (rotateLaw flip) := by
  have hinv (ρ : ProbabilityMeasure (SpinConfiguration 1)) :
      rotateLaw flip (rotateLaw flip ρ) = ρ := by
    apply ProbabilityMeasure.toMeasure_injective
    have he : rotateConfig flip ∘ rotateConfig flip = id := by
      funext σ x
      exact Subtype.ext (neg_neg (σ x).val)
    simp only [rotateLaw, ProbabilityMeasure.toMeasure_map,
      Measure.map_map (rotateConfig flip).measurable (rotateConfig flip).measurable,
      he, Measure.map_id]
  exact Function.LeftInverse.injective (g := rotateLaw flip) hinv

private theorem flip_siteProbe (ν : ProbabilityMeasure (SpinConfiguration 1)) (x : Site) :
    readings (rotateLaw flip ν) (siteProbe x) = -readings ν (siteProbe x) := by
  rw [readings,rotateLaw,ProbabilityMeasure.toMeasure_map,
    integral_map (rotateConfig flip).measurable.aemeasurable
      (siteProbe x).continuous.aestronglyMeasurable]
  exact integral_neg (fun σ => siteProbe x σ)

theorem endpoint_unique (hβ : 0 ≤ β) (hg : IsGibbsState β ν) (hg' : IsGibbsState β μ)
    {m : ℝ} (hm : |m| = spontaneousMagnetization 1 β)
    (hν : ∀ x, readings ν (siteProbe x) = m) (hμ : ∀ x, readings μ (siteProbe x) = m) :
    ν = μ := by
  rcases le_total 0 m with h | h
  · rw [abs_of_nonneg h] at hm
    exact maximal_unique hβ hg hg' (fun x => (hν x).trans hm) (fun x => (hμ x).trans hm)
  · rw [abs_of_nonpos h] at hm
    apply flip_injective
    exact maximal_unique hβ (gibbs_rotate _ hg) (gibbs_rotate _ hg')
      (fun x => by rw [flip_siteProbe,hν,hm]) (fun x => by rw [flip_siteProbe,hμ,hm])

private theorem endpoint_eq_of_segment {a b x y z : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : a+b=1) (he : a*x+b*y=z) (hx : |x| ≤ |z|) (hy : |y| ≤ |z|) : x = z := by
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz] at hx hy
    have h₁ := (le_abs_self _).trans hx
    have h₂ := (le_abs_self _).trans hy
    refine h₁.antisymm (le_of_not_gt fun hlt => ?_)
    have h := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt ha)
      (mul_le_mul_of_nonneg_left h₂ hb.le)
    rw [he, ← add_mul,hs,one_mul] at h
    exact lt_irrefl _ h
  · rw [abs_of_nonpos hz] at hx hy
    have h₁ := neg_le_neg_iff.mp ((neg_le_abs _).trans hx)
    have h₂ := neg_le_neg_iff.mp ((neg_le_abs _).trans hy)
    refine le_antisymm (le_of_not_gt fun hlt => ?_) h₁
    have h := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt ha)
      (mul_le_mul_of_nonneg_left h₂ hb.le)
    rw [he, ← add_mul,hs,one_mul] at h
    exact lt_irrefl _ h

theorem endpoint_pure (hβ : 0 ≤ β) (hg : IsGibbsState β ν) {m : ℝ}
    (hm : |m| = spontaneousMagnetization 1 β) (hν : ∀ x, readings ν (siteProbe x) = m) :
    IsPureGibbsState β ν := by
  refine ⟨⟨ν,hg,rfl⟩,?_⟩
  rintro _ ⟨μ,hμ,rfl⟩ _ ⟨ρ,hρ,rfl⟩ hs
  apply congrArg ProbabilityMeasure.toMeasure
  apply endpoint_unique hβ hμ hg hm _ hν
  intro x
  obtain ⟨a,b,ha,hb,hs,he⟩ := readings_openSegment hs
  have hx := congrFun he (siteProbe x)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hν] at hx
  exact endpoint_eq_of_segment ha hb hs hx
    ((abs_reading_le_spontaneous hβ hμ x).trans_eq hm.symm)
    ((abs_reading_le_spontaneous hβ hρ x).trans_eq hm.symm)

/-- At every nonnegative inverse temperature each vector on the one-component
magnetization sphere determines exactly one stationary Gibbs law. -/
theorem unique_stationary_at_endpoint (hβ : 0 ≤ β) (v : MagnetizationSphere 1 β) :
    ∃! ν : ProbabilityMeasure (SpinConfiguration 1),
      IsTranslationInvariant ν ∧ IsGibbsState β ν ∧ magnetization ν = v.val := by
  obtain ⟨ν,hν,hv⟩ := exists_ergodic_with_mean v
  refine ⟨ν,⟨hν.2.1,hν.1,hv⟩,?_⟩
  rintro μ ⟨ht,hg,he⟩
  have hm : |v.val 0| = spontaneousMagnetization 1 β := by
    rw [← norm_coordinate]
    simpa only [Metric.mem_sphere, dist_zero_right] using v.property
  exact endpoint_unique hβ hg hν.1 hm (fun x => by rw [stationary_siteProbe ht,he])
    (fun x => by rw [stationary_siteProbe hν.2.1,hv])

theorem pure_of_maximal_one (hβ : 0 ≤ β) (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (hm : ‖magnetization ν‖ = spontaneousMagnetization 1 β) : IsPureGibbsState β ν :=
  endpoint_pure hβ hg ((norm_coordinate _).symm.trans hm) (stationary_siteProbe ht)

theorem ergodic_of_maximal_one (hβ : 0 ≤ β) (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (hm : ‖magnetization ν‖ = spontaneousMagnetization 1 β) : IsErgodicGibbsState β ν :=
  ergodic_of_pure ht (pure_of_maximal_one hβ ht hg hm)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
