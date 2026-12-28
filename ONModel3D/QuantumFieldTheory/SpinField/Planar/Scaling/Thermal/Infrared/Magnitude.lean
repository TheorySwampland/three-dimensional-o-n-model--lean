module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Limit
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Read the normalized dipoles on the cluster laws through the same
magnifications of the heated field. Continuity is only asserted on
this cluster set, with no moment topology on the ambient space. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal

open Critical.Interaction Filter MeasureTheory Infrared
open scoped Topology

variable {P Q : FieldLaw 2} {G : ℝ → ℝ} {η Δ : ℝ}

/-- Joint Hermite coordinates provide a metrizable space on which
sequences suffice. Apply scalar transfer also to the bounded continuous
tests defining the weak topology. -/
theorem Infrared.topology_of_trajectory
    (h : Equator.Trajectory (zoom P G) (Infrared.cluster P G)) :
    IsCompact (Infrared.cluster P G) ∧ ∀ (F : FieldLaw 2 → ℝ) (g : ℝ → ℝ),
      (∀ (S : ℕ → ℝ) (Y : FieldLaw 2), Tendsto S atTop atTop →
        Tendsto (zoom P G ∘ S) atTop (𝓝 Y) → Tendsto (g ∘ S) atTop (𝓝 (F Y))) →
      ContinuousOn F (Infrared.cluster P G) := by
  let f : FieldLaw 2 → ProbabilityMeasure (Fin (2 : ℕ+) × ℕ → ℝ) :=
    fun Y => Y.map OrderedPhase.fieldCoordinates
  have hc : Continuous f :=
    ProbabilityMeasure.continuous_map (OrderedPhase.continuous_fieldCoordinates (N := 2))
  have hi : Function.Injective f := fun _ _ he =>
    OrderedPhase.fieldLaw_ext_of_coordinates (congrArg ProbabilityMeasure.toMeasure he)
  have : Nonempty (FieldLaw 2) := ⟨P⟩
  let r := Function.invFun f
  have hr : Function.LeftInverse r f := Function.leftInverse_invFun hi
  have he (z : ↥(f '' Infrared.cluster P G)) :
      r z.val ∈ Infrared.cluster P G ∧ f (r z.val) = z.val := by
    rcases z with ⟨_, Y, hY, rfl⟩
    exact ⟨by simpa only [hr Y], by simp only [hr Y]⟩
  have hcont (F : FieldLaw 2 → ℝ) (g : ℝ → ℝ)
      (hF : ∀ (S : ℕ → ℝ) (Y : FieldLaw 2), Tendsto S atTop atTop →
        Tendsto (zoom P G ∘ S) atTop (𝓝 Y) → Tendsto (g ∘ S) atTop (𝓝 (F Y))) :
      ContinuousOn (F ∘ r) (f '' Infrared.cluster P G) := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
    intro u z hu
    refine h.transfer hc hi hF (u := fun i => r (u i).val) (P := r z.val)
      (fun i => (he (u i)).1) ?_
    simp only [Function.comp_def, (he _).2]
    exact tendsto_subtype_rng.mp hu
  have hr' : ContinuousOn r (f '' Infrared.cluster P G) := by
    intro z hz
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro w
    let F (Y : FieldLaw 2) := ∫ ω, w ω ∂Y.toMeasure
    have hF : Continuous F := ProbabilityMeasure.continuous_integral_boundedContinuousFunction w
    exact hcont F (F ∘ zoom P G) (fun _ Y _ ht => (hF.tendsto Y).comp ht) z hz
  refine ⟨hr.image_image (Infrared.cluster P G) ▸
      (h.compact_image hc).image_of_continuousOn hr',
    fun F g hF => ?_⟩
  exact ((hcont F g hF).comp hc.continuousOn (Set.mapsTo_image _ _)).congr fun Y _ =>
    (congrArg F (hr Y)).symm

theorem Infrared.Extracts.isCompact (h : Extracts P G) : IsCompact (Infrared.cluster P G) :=
  (topology_of_trajectory h.trajectory).1

/-- A scalar measurement with a well-defined limit along every
realization is continuous on the cluster set. -/
theorem Infrared.Extracts.continuousOn (h : Extracts P G)
    {F : FieldLaw 2 → ℝ} {g : ℝ → ℝ}
    (hF : ∀ (S : ℕ → ℝ) (Y : FieldLaw 2), Tendsto S atTop atTop →
      Tendsto (zoom P G ∘ S) atTop (𝓝 Y) → Tendsto (g ∘ S) atTop (𝓝 (F Y))) :
    ContinuousOn F (Infrared.cluster P G) :=
  (topology_of_trajectory h.trajectory).2 F g hF

/-- The radial normalization of each cluster law is intrinsic. -/
theorem Reheat.Orbit.power (h : Reheat.Orbit P G η) (hQ : Q ∈ Infrared.cluster P G)
    (hs : Scales Q Δ) : ∀ t > (0 : ℝ), Reheat.profile Q t = t^(-2*Δ) := by
  have := OrderedPhase.fieldLaw_t2Space 2
  obtain ⟨S, hS, ht⟩ := hQ
  obtain ⟨φ, Y, hφ, hl, _, h₁, _⟩ := h.extract (hS.eventually_gt_atTop 0)
  have hy : Y = Q := tendsto_nhds_unique hl.1 (ht.comp hφ.tendsto_atTop)
  subst Y
  exact fun _ hu => h.tests.profile_scale ((hS.comp hφ.tendsto_atTop).eventually_gt_atTop 0)
    hl h₁ hs hu

/-- Continuity at fixed relative radii is derived before taking the
large-separation limit. -/
theorem Reheat.Orbit.continuousOn_covariance (h : Reheat.Orbit P G η) (hx : Extracts P G)
    (H A : Dipole) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ContinuousOn (fun Y => covariance Y (Reheat.profile Y) H A r s) (Infrared.cluster P G) := by
  have := OrderedPhase.fieldLaw_t2Space 2
  apply hx.continuousOn (g := fun x => covariance P G H A (r*x) (s*x))
  intro S Y hS ht
  refine tendsto_of_subseq_tendsto fun ψ hψ => ?_
  have hu := hS.comp hψ
  obtain ⟨φ, Z, hφ, hl, _, _, hp, hg⟩ := h.extract (hu.eventually_gt_atTop 0)
  have hz : Z = Y := tendsto_nhds_unique hl.1 ((ht.comp hψ).comp hφ.tendsto_atTop)
  subst Z
  refine ⟨φ, (tendsto_covariance_of_tendsto hl
    (g := fun i t => G (t * S (ψ (φ i))) / G (S (ψ (φ i)))) (G := Reheat.profile Y)
    H A (hg r hr) (hg s hs) (hp.positive _ hr).ne' (hp.positive _ hs).ne').congr' ?_⟩
  filter_upwards [(hu.comp hφ.tendsto_atTop).eventually_gt_atTop 0] with i hi
  exact covariance_zoom P H A hi (h.strict.positive _ hi) hr hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal
