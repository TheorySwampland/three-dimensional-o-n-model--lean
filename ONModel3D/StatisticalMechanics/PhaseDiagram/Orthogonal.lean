module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Extreme
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Orthogonal invariance of the exact surface measure and lattice specification.
Every point of the magnetization sphere is realized by an ergodic Gibbs law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open scoped Pointwise

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

def rotatePoint (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (x : Spin N) : Spin N :=
  ⟨U x.val, by rw [Metric.mem_sphere, dist_zero_right, U.norm_map]; simp⟩

theorem continuous_rotatePoint (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) :
    Continuous (rotatePoint U) :=
  (U.continuous.comp continuous_subtypeVal).subtype_mk (fun x => (rotatePoint U x).property)

def rotateSpin (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) : Spin N ≃ₜ Spin N where
  toFun := rotatePoint U
  invFun := rotatePoint U.symm
  left_inv x := Subtype.ext (U.symm_apply_apply x.val)
  right_inv x := Subtype.ext (U.apply_symm_apply x.val)
  continuous_toFun := continuous_rotatePoint U
  continuous_invFun := continuous_rotatePoint U.symm

def rotatePattern (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (Λ : Finset Site) :
    Pattern N Λ ≃ₜ Pattern N Λ :=
  Homeomorph.piCongrRight fun _ => rotateSpin U

def rotateConfig (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) :
    SpinConfiguration N ≃ₜ SpinConfiguration N :=
  Homeomorph.piCongrRight fun _ => rotateSpin U

def rotateLaw (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N)
    (ν : ProbabilityMeasure (SpinConfiguration N)) : ProbabilityMeasure (SpinConfiguration N) :=
  ν.map (rotateConfig U)

variable (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N)

theorem rotateSpin_measurePreserving : MeasurePreserving (rotateSpin U) (sphereLaw N) (sphereLaw N) := by
  refine ⟨(rotateSpin U).measurable, Measure.ext fun E hE => ?_⟩
  have he : Set.Ioo (0 : ℝ) 1 • (Subtype.val '' (rotateSpin U ⁻¹' E)) =
      U ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' E)) := by
    ext v
    constructor
    · rintro ⟨a,ha,_,⟨x,hx,rfl⟩,rfl⟩
      exact Set.mem_smul.mpr ⟨a,ha,U x.val,⟨rotateSpin U x,hx,rfl⟩,(U.map_smul a x.val).symm⟩
    · intro hv
      obtain ⟨a,ha,_,⟨x,hx,rfl⟩,he⟩ := Set.mem_smul.mp hv
      refine Set.mem_smul.mpr ⟨a,ha,U.symm x.val,⟨(rotateSpin U).symm x,?_,rfl⟩,?_⟩
      · exact Set.mem_preimage.mpr (by rw [Homeomorph.apply_symm_apply]; exact hx)
      · apply U.injective
        rw [U.map_smul, U.apply_symm_apply, he]
  rw [Measure.map_apply (rotateSpin U).measurable hE, sphereLaw, smul_apply, smul_apply,
    Measure.toSphere_apply' _ ((rotateSpin U).measurable hE), Measure.toSphere_apply' _ hE,
    he, U.measurePreserving.measure_preimage_emb U.toHomeomorph.measurableEmbedding]

theorem rotatePattern_measurePreserving (Λ : Finset Site) :
    MeasurePreserving (rotatePattern U Λ) (reference N Λ) (reference N Λ) :=
  measurePreserving_pi (fun _ : ↥Λ => sphereLaw N) (fun _ => sphereLaw N)
    (f := fun _ => rotateSpin U) (fun _ => rotateSpin_measurePreserving U)

theorem rotate_field (Λ : Finset Site) (b : Site → SpinSpace N) (η : Pattern N Λ) (x : Site) :
    field Λ (U ∘ b) (rotatePattern U Λ η) x = U (field Λ b η x) := by
  by_cases h : x ∈ Λ
  · rw [field, field, dite_eq_left h, dite_eq_left h]
    rfl
  · rw [field, field, dite_eq_right h, dite_eq_right h]
    rfl

theorem rotate_weight (β : ℝ) (Λ : Finset Site) (b : Site → SpinSpace N) (η : Pattern N Λ) :
    weight β Λ (U ∘ b) (rotatePattern U Λ η) = weight β Λ b η := by
  let u := field Λ (U ∘ b) (rotatePattern U Λ η)
  change Real.exp (β * ∑ e ∈ incidentBonds Λ, ⟪u e.1, u (target e)⟫_ℝ) = _
  simp only [u, rotate_field, U.inner_map_map]
  rfl

theorem rotate_expectation (β : ℝ) (Λ : Finset Site) (b : Site → SpinSpace N)
    (F : Pattern N Λ → ℝ) :
    finiteExpectation β Λ (U ∘ b) F =
      finiteExpectation β Λ b (fun η => F (rotatePattern U Λ η)) := by
  have h (G : Pattern N Λ → ℝ) := (rotatePattern_measurePreserving U Λ).integral_comp
    (rotatePattern U Λ).measurableEmbedding G
  unfold finiteExpectation
  dsimp only
  rw [← h (fun η => F η * weight β Λ (U ∘ b) η), ← h (weight β Λ (U ∘ b))]
  simp only [rotate_weight]

theorem rotate_fill (Λ : Finset Site) (σ : SpinConfiguration N) (η : Pattern N Λ) :
    fillRegion Λ (rotateConfig U σ) (rotatePattern U Λ η) =
      rotateConfig U (fillRegion Λ σ η) := by
  funext x
  change _ = rotateSpin U (fillRegion Λ σ η x)
  by_cases h : x ∈ Λ
  · simp only [fillRegion, dite_eq_left h]
    rfl
  · simp only [fillRegion, dite_eq_right h]
    rfl

theorem rotate_resample (β : ℝ) (Λ : Finset Site) (F : C(SpinConfiguration N, ℝ))
    (σ : SpinConfiguration N) :
    resample β Λ F (rotateConfig U σ) =
      resample β Λ (F.comp ⟨rotateConfig U,(rotateConfig U).continuous⟩) σ := by
  change finiteExpectation β Λ (U ∘ (fun x => (σ x).val))
    (fun η => F (fillRegion Λ (rotateConfig U σ) η)) = _
  rw [rotate_expectation]
  simp only [rotate_fill]
  rfl

theorem gibbs_rotate (hν : IsGibbsState β ν) : IsGibbsState β (rotateLaw U ν) := by
  rw [isGibbsState_iff]
  intro Λ S F
  rw [rotateLaw, ProbabilityMeasure.toMeasure_map,
    integral_map (rotateConfig U).measurable.aemeasurable (observe F).continuous.aestronglyMeasurable,
    integral_map (rotateConfig U).measurable.aemeasurable
      (continuous_resample β Λ (observe F)).aestronglyMeasurable]
  simp only [rotate_resample]
  exact hν Λ S (F.comp ⟨rotatePattern U S,(rotatePattern U S).continuous⟩)

theorem stationary_rotate (ht : IsTranslationInvariant ν) :
    IsTranslationInvariant (rotateLaw U ν) := by
  apply (translationInvariant_iff _).mpr
  intro a
  have he : translate a (rotateLaw U ν) = rotateLaw U (translate a ν) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [translate,rotateLaw,ProbabilityMeasure.toMeasure_map,
      Measure.map_map (continuous_shift a).measurable (rotateConfig U).measurable,
      Measure.map_map (rotateConfig U).measurable (continuous_shift a).measurable]
    rfl
  rw [he, (translationInvariant_iff ν).mp ht a]

theorem magnetization_rotate (ν : ProbabilityMeasure (SpinConfiguration N)) :
    magnetization (rotateLaw U ν) = U (magnetization ν) := by
  rw [magnetization, rotateLaw, ProbabilityMeasure.toMeasure_map,
    integral_map (rotateConfig U).measurable.aemeasurable
      (continuous_spin N 0).aestronglyMeasurable]
  exact U.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm
    (integrable_spin ν 0)

/-- All points on the sphere used to index phases are attained. -/
theorem exists_ergodic_with_mean (v : MagnetizationSphere N β) :
    ∃ ν : ProbabilityMeasure (SpinConfiguration N),
      IsErgodicGibbsState β ν ∧ magnetization ν = v.val := by
  obtain ⟨ν,ht,hg,hm⟩ := exists_maximizer N β
  have hv : ‖v.val‖ = spontaneousMagnetization N β := by
    simpa only [Metric.mem_sphere, dist_zero_right] using v.property
  let V := (ℝ ∙ (magnetization ν - v.val))ᗮ.reflection
  have he : magnetization (rotateLaw V ν) = v.val :=
    (magnetization_rotate V ν).trans (Submodule.reflection_sub (hm.trans hv.symm))
  obtain ⟨μ,hμ,hv'⟩ := exists_ergodic_of_max (stationary_rotate V ht) (gibbs_rotate V hg)
    (by rw [he,hv])
  exact ⟨μ,hμ,hv'.trans he⟩

/-- For any continuous local observation, freely sampled cubes are exactly
orthogonally invariant, including radii for which the observation is undefined. -/
theorem freeExpectation_rotate (β : ℝ) (r : ℕ) (S : Finset Site) (F : C(Pattern N S, ℝ)) :
    freeExpectation β r S (F.comp ⟨rotatePattern U S,(rotatePattern U S).continuous⟩) =
      freeExpectation β r S F := by
  by_cases h : S ⊆ box r
  · rw [freeExpectation, freeExpectation, dite_eq_left h, dite_eq_left h]
    have h0 : U ∘ (0 : Site → SpinSpace N) = 0 := by
      funext x
      exact U.map_zero
    have he := rotate_expectation U β (box r) 0
      (fun η => F (fun i => η ⟨i.val,h i.property⟩))
    rw [h0] at he
    exact he.symm
  · simp only [freeExpectation, dite_eq_right h]

/-- Symmetry passes to every subsequential free limit, even when no full
limit or invariance under lattice translations is known. -/
theorem rotate_free_limit {ι : Type*} {l : Filter ι} [l.NeBot] {r : ι → ℕ} {t : ι → ℝ}
    (hν : ∀ (S : Finset Site) (F : C(Pattern N S, ℝ)),
      Tendsto (fun i => freeExpectation (t i) (r i) S F) l
        (𝓝 (∫ σ, observe F σ ∂ν.toMeasure))) : rotateLaw U ν = ν := by
  apply ext_of_observe
  intro S F
  rw [rotateLaw, ProbabilityMeasure.toMeasure_map, integral_map
    (rotateConfig U).measurable.aemeasurable (observe F).continuous.aestronglyMeasurable]
  have h := hν S (F.comp ⟨rotatePattern U S,(rotatePattern U S).continuous⟩)
  simp only [freeExpectation_rotate] at h
  exact tendsto_nhds_unique h (hν S F)

theorem rotate_free (hν : IsFreeBoundaryState β ν) : rotateLaw U ν = ν :=
  rotate_free_limit U (t := fun _ => β) (r := id) (l := atTop) hν

theorem magnetization_eq_zero_of_neg
    (he : rotateLaw (LinearIsometryEquiv.neg ℝ (E := SpinSpace N)) ν = ν) :
    magnetization ν = 0 := by
  have h : magnetization ν = -magnetization ν :=
    (congrArg magnetization he.symm).trans (magnetization_rotate _ ν)
  ext i
  have hi : magnetization ν i = -magnetization ν i := congrArg (fun v : SpinSpace N => v i) h
  exact eq_zero_of_neg_eq hi.symm

theorem magnetization_free (hν : IsFreeBoundaryState β ν) : magnetization ν = 0 :=
  magnetization_eq_zero_of_neg (rotate_free _ hν)

theorem spontaneousMagnetization_zero_of_stationary_unique
    (hu : {μ : ProbabilityMeasure (SpinConfiguration N) |
      IsTranslationInvariant μ ∧ IsGibbsState β μ}.Subsingleton) :
    spontaneousMagnetization N β = 0 := by
  obtain ⟨ν,ht,hg,hm⟩ := exists_maximizer N β
  have hz : magnetization ν = 0 := magnetization_eq_zero_of_neg
    (hu ⟨stationary_rotate _ ht, gibbs_rotate _ hg⟩ ⟨ht,hg⟩)
  rw [← hm,hz,norm_zero]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
