module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Joint Hermite coordinates detect weak convergence on the actual
probe cluster set, which is compact and metrizable. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator

open Filter Set
open scoped Topology

open Critical MeasureTheory NonGaussian TopologicalSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}

/-- The continuous-time trajectory uses all positive spacings. -/
theorem probe_trajectory (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) : Trajectory (law ν S (probeUnit ν S p) ∘ Selection.Speed.spacing)
      (clusterLaws ν S p) := by
  have hv (t : ℕ → ℝ) (ht : Tendsto t atTop atTop) : Vanishing (Selection.Speed.spacing ∘ t) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  constructor
  · intro P
    constructor
    · rintro ⟨a, ha, hP⟩
      refine ⟨fun i => -Real.log (a i).val, Selection.Speed.tendsto_neg_log ha, ?_⟩
      simpa only [Function.comp_def, Selection.Speed.spacing_neg_log] using hP
    · rintro ⟨t, ht, hP⟩
      exact ⟨Selection.Speed.spacing ∘ t, hv t ht, hP⟩
  · intro t ht
    obtain ⟨k, P, hk, hl, _⟩ := probe_extract hν hS hp (hv t ht)
    exact ⟨k, P, hk, hl.1⟩

/-- For field laws, bounded continuous tests lift convergence from a
metrizable profile on the actual cluster set. -/
private theorem topology_of_profile {Z : Type*} [TopologicalSpace Z] [MetrizableSpace Z]
    {Y : ℝ → FieldLaw 2} {K : Set (FieldLaw 2)} {profile : FieldLaw 2 → Z}
    (h : Trajectory Y K) (hc : Continuous profile) (hi : Function.Injective profile) :
    IsCompact K ∧ MetrizableSpace K := by
  let := metrizableSpaceMetric Z
  have : Nonempty (FieldLaw 2) := ⟨h.nonempty.choose⟩
  let r := Function.invFun profile
  have hr : Function.LeftInverse r profile := Function.leftInverse_invFun hi
  have he (z : ↥(profile '' K)) : r z.val ∈ K ∧ profile (r z.val) = z.val := by
    rcases z with ⟨_, P, hP, rfl⟩
    exact ⟨by simpa only [hr P], by simp only [hr P]⟩
  have hcont : ContinuousOn r (profile '' K) := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
    intro u z hu
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    let F (P : FieldLaw 2) := ∫ ω, f ω ∂P.toMeasure
    have hF : Continuous F := ProbabilityMeasure.continuous_integral_boundedContinuousFunction f
    refine h.transfer hc hi (f := F) (g := F ∘ Y) (u := fun i => r (u i).val) (P := r z.val)
      (fun _ P _ hP => (hF.tendsto P).comp hP) (fun i => (he (u i)).1) ?_
    simp only [Function.comp_def, (he _).2]
    exact tendsto_subtype_rng.mp hu
  have hk : IsCompact K := hr.image_image K ▸ (h.compact_image hc).image_of_continuousOn hcont
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  have hco : Continuous (profile ∘ (Subtype.val : K → FieldLaw 2)) := hc.comp continuous_subtypeVal
  exact ⟨hk, (hco.isClosedEmbedding (hi.comp Subtype.val_injective)).isEmbedding.metrizableSpace⟩

private theorem clusterLaws_topology (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) : IsCompact (clusterLaws ν S p) ∧ MetrizableSpace ↥(clusterLaws ν S p) := by
  refine topology_of_profile (probe_trajectory hν hS hp)
    (ProbabilityMeasure.continuous_map (OrderedPhase.continuous_fieldCoordinates (N := 2))) ?_
  exact fun _ _ h => OrderedPhase.fieldLaw_ext_of_coordinates
    (congrArg ProbabilityMeasure.toMeasure h)

theorem clusterLaws_compact (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) : IsCompact (clusterLaws ν S p) :=
  (clusterLaws_topology hν hS hp).1

theorem clusterLaws_metrizable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) : MetrizableSpace ↥(clusterLaws ν S p) :=
  (clusterLaws_topology hν hS hp).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator
