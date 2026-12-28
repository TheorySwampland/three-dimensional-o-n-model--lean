module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Trace.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Probe
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace

/-! From a fixed endpoint to the vanishing trace on a quiet orbit.
Only the cluster set needs a countable neighborhood basis. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law

open Filter MeasureTheory TopologicalSpace
open scoped Topology

namespace Evolution

variable {X : Type*} [TopologicalSpace X] {K : Set X} {S : ℝ → X → X}
  {A m δ D : X → ℝ} {r : ℝ} {P Q : X}

theorem fixed_of_translate (h : Evolution K S m δ) (hP : P ∈ K)
    {s : ℝ} (hs : S s P ∈ fixed K S) : P ∈ fixed K S := by
  have he : P = S s P := by
    simpa only [← h.add P hP, neg_add_cancel, h.zero P hP] using hs.2 (-s)
  exact he.symm ▸ hs

variable [FirstCountableTopology ↥K]

/-- A fixed accumulation point simultaneously forces all fixed translates
of a single sequence of trace observations to vanish. -/
theorem trace_sequence (h : Evolution K S m δ) (hP : P ∈ K)
    (hQ : Q ∈ fixed K S) (he : MapClusterPt Q atTop (fun t => S t P))
    (hc : ContinuousOn A K) (hz : A Q = 0) :
    ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧
      ∀ u, Tendsto (fun j => A (S (s j + u) P)) atTop (𝓝 0) := by
  let R : K := ⟨Q, hQ.1⟩
  let Y (t : ℝ) : K := ⟨S t P, h.invariant P hP t⟩
  have hY : MapClusterPt R atTop Y := by
    apply (Topology.IsInducing.subtypeVal.mapClusterPt_iff (x := R) (l := map Y atTop)).mp
    rw [← mapClusterPt_comp]
    exact he
  obtain ⟨s, hs, ht⟩ := hY.exists_seq_tendsto
  refine ⟨s, ht, fun u => ?_⟩
  have hv := ((continuousOn_iff_continuous_domRestrict.mp hc).comp
    (h.continuous_restrict u)).tendsto R |>.comp hs
  change Tendsto (fun j => A (S u (S (s j) P))) atTop (𝓝 (A (S u Q))) at hv
  rw [hQ.2 u, hz] at hv
  exact hv.congr fun j => by rw [add_comm, h.add P hP]

/-- The spectral inequality is needed only on equality orbits.
No identity between the dimensions at different endpoints is used. -/
theorem equality_eq_fixed [T2Space X] (h : Evolution K S m δ)
    (hk : IsCompact K) (a : Axis K S δ D r)
    (hc : ContinuousOn A K) (hz : ∀ P ∈ K, A P = 0 ↔ P ∈ fixed K S)
    (ht : ∀ P ∈ equality K S δ, Nonempty (Trace.Profile (fun t => A (S t P)))) :
    equality K S δ = fixed K S := by
  refine Set.Subset.antisymm ?_ h.fixed_subset_equality
  intro P hP
  obtain ⟨Q, hQ, hlim⟩ := (h.fixed_at_ends hk a hP.1).2
  obtain ⟨s, _, hs⟩ := h.trace_sequence hP.1 hQ hlim hc ((hz Q hQ.1).mpr hQ)
  obtain ⟨v⟩ := ht P hP
  obtain ⟨t, hzero⟩ := v.exists_zero hs
  exact h.fixed_of_translate hP.1 ((hz _ (h.invariant P hP.1 t)).mp hzero)

end Evolution

open Critical NonGaussian Orbit

/-- The equality-set identification for the actual normalized dilation flow. -/
theorem probe_equality {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {m δ D A : FieldLaw 2 → ℝ} {r : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hi : Increment (clusterLaws ν S p) (timeAct p) m δ)
    (hu : UpperSemicontinuousOn m (clusterLaws ν S p))
    (a : Axis (clusterLaws ν S p) (timeAct p) δ D r)
    (hc : ContinuousOn A (clusterLaws ν S p))
    (hz : ∀ P ∈ clusterLaws ν S p, A P = 0 ↔ ∀ t, timeAct p t P = P)
    (ht : ∀ P ∈ equality (clusterLaws ν S p) (timeAct p) δ,
      Nonempty (Trace.Profile (fun t => A (timeAct p t P)))) :
    equality (clusterLaws ν S p) (timeAct p) δ = fixed (clusterLaws ν S p) (timeAct p) := by
  have := OrderedPhase.fieldLaw_t2Space 2
  have := clusterLaws_metrizable hν hS hp
  exact (probe_evolution hν hS hp hi hu).equality_eq_fixed (clusterLaws_compact hν hS hp)
    a hc (fun P hP => (hz P hP).trans (and_iff_right hP).symm) ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law
