module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace

/-! Fixed fields in the probe-normalized cluster set. The angular
increment and the equality case of the axis comparison are inputs.
Neither uniqueness nor full-mesh convergence is required. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law

open Critical Critical.Interaction MeasureTheory NonGaussian Orbit Filter Set

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {m δ D : FieldLaw 2 → ℝ} {r : ℝ}

theorem probe_increment (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hd : ∀ P ∈ clusterLaws ν S p, 0 ≤ δ P)
    (hl : LowerSemicontinuousOn δ (clusterLaws ν S p))
    (hint : ∀ P ∈ clusterLaws ν S p, ∀ a b,
      IntervalIntegrable (fun t => δ (timeAct p t P)) volume a b)
    (hm : ∀ P ∈ clusterLaws ν S p, ∀ t, m (timeAct p t P) =
      m P + Real.pi * ∫ u in (0 : ℝ)..t, δ (timeAct p u P)) :
    Increment (clusterLaws ν S p) (timeAct p) m δ where
  invariant := fun _ hP => timeAct_mem hν hS hp hP
  nonneg := hd
  lower := fun _ hP t ht => (lowerSemicontinuousOn_univ_iff.mp
    (hl.comp (continuous_timeAct hν hS hp hP).continuousOn
      (fun u _ => timeAct_mem hν hS hp hP u))) t 0 ht
  integrable := hint
  increment := hm

/-- A fixed accumulation point exists at each end of each orbit.
The two accumulation points may be distinct. -/
theorem probe_endpoints (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hi : Increment (clusterLaws ν S p) (timeAct p) m δ)
    (hu : UpperSemicontinuousOn m (clusterLaws ν S p))
    (a : Axis (clusterLaws ν S p) (timeAct p) δ D r)
    {P : FieldLaw 2} (hP : P ∈ clusterLaws ν S p) :
    (∃ Q ∈ fixed (clusterLaws ν S p) (timeAct p),
      MapClusterPt Q atBot (fun t => timeAct p t P)) ∧
    (∃ Q ∈ fixed (clusterLaws ν S p) (timeAct p),
      MapClusterPt Q atTop (fun t => timeAct p t P)) := by
  have := OrderedPhase.fieldLaw_t2Space 2
  exact (probe_evolution hν hS hp hi hu).fixed_at_ends (clusterLaws_compact hν hS hp) a hP

/-- The invariant measure may be stationary for just the sampling time
of the axis observation. Its entire support consists of fixed laws. -/
theorem probe_support (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hi : Increment (clusterLaws ν S p) (timeAct p) m δ)
    (hu : UpperSemicontinuousOn m (clusterLaws ν S p))
    (a : Axis (clusterLaws ν S p) (timeAct p) δ D r)
    [MeasurableSpace ↥(clusterLaws ν S p)] [BorelSpace ↥(clusterLaws ν S p)]
    {ρ : Measure ↥(clusterLaws ν S p)} [IsFiniteMeasure ρ]
    (hρ : MeasurePreserving ((probe_evolution hν hS hp hi hu).restrict r) ρ ρ) :
    ρ.support ⊆ Subtype.val ⁻¹' fixed (clusterLaws ν S p) (timeAct p) := by
  have := OrderedPhase.fieldLaw_t2Space 2
  exact (probe_evolution hν hS hp hi hu).support_subset (clusterLaws_compact hν hS hp) a hρ

/-- The exponent identified by the equality case agrees with the
dimension read from the original probe at every fixed law. -/
theorem fixed_laws (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hi : Increment (clusterLaws ν S p) (timeAct p) m δ)
    (hu : UpperSemicontinuousOn m (clusterLaws ν S p))
    (hr : 0 < r) (hc : ContinuousOn D (clusterLaws ν S p))
    (hm : ∀ P ∈ equality (clusterLaws ν S p) (timeAct p) δ, D P ≤ D (timeAct p r P))
    (he : ∀ P ∈ equality (clusterLaws ν S p) (timeAct p) δ, D (timeAct p r P) = D P →
      Scales P ((3 - D P) / 2)) :
    let F := fixed (clusterLaws ν S p) (timeAct p)
    F.Nonempty ∧ IsCompact F ∧ ContinuousOn (dimension p) F ∧
    ∀ P ∈ F, P ∈ equality (clusterLaws ν S p) (timeAct p) δ ∧
      D (timeAct p r P) = D P ∧ Scales P (dimension p P) ∧ D P = 3 - 2 * dimension p P ∧
      1 / 2 ≤ dimension p P ∧ dimension p P ≤ 3 / 2 := by
  have := OrderedPhase.fieldLaw_t2Space 2
  have a := axis_of_scales hν hS hp hr hc hm fun P hP h => ⟨_, he P hP h⟩
  have hn := (probe_evolution hν hS hp hi hu).fixed_nonempty
    (clusterLaws_compact hν hS hp) (cluster_nonempty hν hS hp) a
  exact ⟨hn, fixed_compact hν hS hp, (continuousOn_dimension hν hS hp).mono (fun _ hP => hP.1),
    fun _ hP => ⟨hi.fixed_subset_equality hP, congrArg D (hP.2 r),
      (scales_iff hν hS hp hP).mpr rfl, axis_reading hν hS hp hi he hP,
      dimension_coarse hν hS hp hP⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law
