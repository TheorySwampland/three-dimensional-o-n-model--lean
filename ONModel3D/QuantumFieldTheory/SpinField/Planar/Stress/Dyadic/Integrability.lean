module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Wall
public import ONModel3D.StatisticalMechanics.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Linear

/-!
# Integrable observables of one cubic type

Integrability is independent of the surrounding volume once the support
is inside the update region. This uses only compactness and positivity
of the window density at each fixed radius.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical NonGaussian StatisticalMechanics Filter MeasureTheory
open scoped Topology

variable {X Y : Observable} {p : Part} {r n : ℕ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {β : ℝ}

/-- The fourfold free box resamples every box inside the observation radius. -/
theorem freeCube_resamples (hn : 0 < n) (hr : r ≤ n) :
    ResamplesWindow betaChi (box r) (freeCube n) :=
  fun F => integral_resample_of_interior _ (freeCube_interior hn hr) _ _ (observe F)

private theorem integrable_density_iff {Λ : Finset Site} {F : Pattern 2 Λ → ℝ}
    (D : C(Pattern 2 Λ, ℝ)) (hD : ∀ η, 0 < D η) :
    Integrable F ((reference 2 Λ).withDensity fun η => ENNReal.ofReal (D η)) ↔
      Integrable F (reference 2 Λ) := by
  rw [integrable_withDensity_iff_integrable_smul' D.continuous.measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hD _).le, smul_eq_mul]
  constructor
  · intro hi
    let I : C(Pattern 2 Λ, ℝ) := ⟨_, D.continuous.inv₀ fun η => (hD η).ne'⟩
    have hh := hi.bdd_mul I.continuous.aestronglyMeasurable
      (Eventually.of_forall I.norm_coe_le_norm)
    simpa only [I, ContinuousMap.coe_mk, Pi.inv_apply, inv_mul_cancel_left₀ (hD _).ne'] using hh
  exact fun hi => hi.bdd_mul D.continuous.aestronglyMeasurable
    (Eventually.of_forall D.norm_coe_le_norm)

/-- The precise Gibbs density in a fixed window is positive with bounded
reciprocal. The constants in this argument may depend on the window. -/
theorem integrable_iff_reference (hX : Measurable X) (hs : DependsOn X (box r : Set Site))
    (hν : ResamplesWindow β (box r) ν) :
    Integrable X ν.toMeasure ↔
      Integrable (fun η => X (fillRegion (box r) (exterior 0) η)) (reference 2 (box r)) := by
  let F := fun η => X (fillRegion (box r) (exterior 0) η)
  have hF : Measurable F := hX.comp (continuous_fill _ _).measurable
  have hm : Measurable ((box r).restrict (π := fun _ => Spin 2)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have he : X = F ∘ (box r).restrict := by
    funext σ
    exact hs fun x hx => by simp [fillRegion, show x ∈ box r from hx]
  calc
    Integrable X ν.toMeasure ↔
        Integrable F (ν.toMeasure.map ((box r).restrict (π := fun _ => Spin 2))) := by
      rw [integrable_map_measure hF.aestronglyMeasurable hm.aemeasurable, he]
    _ ↔ _ := by
      rw [marginal_eq_withDensity hν]
      exact integrable_density_iff _ (windowDensity_pos β ν)

/-- The fixed-polarization domain obtained by replacing the pointwise
bound in `Admissible` by local integrability. -/
structure IntegrableProbe (p : Part) (X : Observable) : Prop where
  measurable : Measurable X
  supported : ∃ r : ℕ, DependsOn X (box r : Set Site)
  orthogonal : ∀ O : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2, ∀ σ τ : SpinConfiguration 2,
    (∀ x, (τ x).val = O (σ x).val) → X τ = X σ
  projected : project p X = X
  integrable : ∀ᶠ n in atTop, Integrable X (freeCube n).toMeasure

namespace IntegrableProbe

theorem of_admissible (h : Admissible p X) : IntegrableProbe p X :=
  ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, .of_forall fun _ =>
    (IsBoundedObservable.of_admissible h).integrable _⟩

theorem integrable_at (hX : IntegrableProbe p X) (hs : DependsOn X (box r : Set Site))
    (hν : ResamplesWindow β (box r) ν) : Integrable X ν.toMeasure := by
  obtain ⟨k, hk, hk', hi⟩ := ((eventually_gt_atTop 0).and
    ((eventually_ge_atTop r).and hX.integrable)).exists
  exact (integrable_iff_reference hX.measurable hs hν).mpr
    ((integrable_iff_reference hX.measurable hs (freeCube_resamples hk hk')).mp hi)

theorem of_reference (hX : Measurable X) (hs : DependsOn X (box r : Set Site))
    (hO : ∀ O : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2, ∀ σ τ : SpinConfiguration 2,
      (∀ x, (τ x).val = O (σ x).val) → X τ = X σ)
    (hp : project p X = X)
    (hi : Integrable (fun η => X (fillRegion (box r) (exterior 0) η)) (reference 2 (box r))) :
    IntegrableProbe p X := by
  refine ⟨hX, ⟨r, hs⟩, hO, hp, ?_⟩
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop r] with n hn hr
  exact (integrable_iff_reference hX hs (freeCube_resamples hn hr)).mpr hi

theorem integrable_free (hX : IntegrableProbe p X) (hs : DependsOn X (box r : Set Site))
    (hn : 0 < n) (hr : r ≤ n) : Integrable X (freeCube n).toMeasure :=
  hX.integrable_at hs (freeCube_resamples hn hr)

theorem integrable_state (hX : IntegrableProbe p X) (hν : IsFreeBoundaryState β ν) :
    Integrable X ν.toMeasure := by
  obtain ⟨_, hs⟩ := hX.supported
  exact hX.integrable_at hs (resamplesWindow_of_gibbs (free_isGibbs hν) _)

theorem smul (hX : IntegrableProbe p X) (a : ℝ) : IntegrableProbe p (a • X) := by
  obtain ⟨r, hr⟩ := hX.supported
  refine ⟨hX.measurable.const_smul a, ⟨r, ?_⟩, ?_, ?_, ?_⟩
  · intro σ τ he
    exact congrArg (a * ·) (hr he)
  · intro O σ τ he
    exact congrArg (a * ·) (hX.orthogonal O σ τ he)
  · rw [project_smul, hX.projected]
  exact hX.integrable.mono fun _ hi => hi.const_mul _

theorem sub (hX : IntegrableProbe p X) (hY : IntegrableProbe p Y) : IntegrableProbe p (X - Y) := by
  obtain ⟨r, hr⟩ := hX.supported
  obtain ⟨s, hs⟩ := hY.supported
  refine ⟨hX.measurable.sub hY.measurable, ⟨max r s, ?_⟩, ?_, ?_, ?_⟩
  · intro σ τ he
    rw [Pi.sub_apply, Pi.sub_apply, dependsOn_box_mono (le_max_left r s) hr he,
      dependsOn_box_mono (le_max_right r s) hs he]
  · intro O σ τ he
    rw [Pi.sub_apply, Pi.sub_apply, hX.orthogonal O σ τ he, hY.orthogonal O σ τ he]
  · rw [project_sub, hX.projected, hY.projected]
  filter_upwards [hX.integrable, hY.integrable] with _ hi hj using hi.sub hj

end IntegrableProbe

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
