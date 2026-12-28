module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Mesh
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Heat readings tracked along converging integer samples are
automatically continuous on the full cluster set. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace

open Critical Collision NonGaussian Filter MeasureTheory
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {A : FieldLaw 2 → ℝ} {t : Trial}

theorem trajectory (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    Trajectory (fun s : ℝ => sample ν S p ⌊s⌋₊) (clusterLaws ν S p) := by
  have hv (s : ℕ → ℝ) (hs : Tendsto s atTop atTop) :
      Vanishing (fun j => mesh ⌊s j⌋₊) := vanishing.comp (tendsto_nat_floor_atTop.comp hs)
  constructor
  · intro Q
    constructor
    · intro hQ
      obtain ⟨k, hk, hl⟩ := realizes hν hS hp hQ
      refine ⟨fun j => (k j : ℝ), tendsto_natCast_atTop_atTop.comp hk, ?_⟩
      simpa only [Function.comp_def, Nat.floor_natCast] using! hl
    · rintro ⟨s, hs, h⟩
      exact ⟨_, hv s hs, h⟩
  · intro s hs
    obtain ⟨k, Q, hk, hl, _⟩ := probe_extract hν hS hp (hv s hs)
    exact ⟨k, Q, hk, hl.1⟩

theorem Trial.Tracks.continuous (h : t.Tracks ν S p A)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    ContinuousOn A (clusterLaws ν S p) := by
  have := clusterLaws_metrizable hν hS hp
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro u Q hu
  have hc := ProbabilityMeasure.continuous_map (OrderedPhase.continuous_fieldCoordinates (N := 2))
  refine (trajectory hν hS hp).transfer hc ?_ (f := A)
    (g := fun s : ℝ => (t.band ⌊s⌋₊).heat)
    (u := fun j => (u j).val) (P := Q.val) ?_ (fun j => (u j).property)
    ((hc.tendsto _).comp (tendsto_subtype_rng.mp hu))
  · exact fun _ _ he => OrderedPhase.fieldLaw_ext_of_coordinates
      (congrArg ProbabilityMeasure.toMeasure he)
  · exact fun s P hs hP => h _ P (tendsto_nat_floor_atTop.comp hs) hP

theorem Trial.Tracks.heat_zero (h : t.Tracks ν S p A)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hz : ∀ Q ∈ clusterLaws ν S p, A Q = 0) :
    Tendsto (fun j => (t.band j).heat) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun k hk => ?_
  have hv : Vanishing (mesh ∘ k) := vanishing.comp hk
  obtain ⟨i, Q, hi, hl, _⟩ := probe_extract hν hS hp hv
  have hQ : Q ∈ clusterLaws ν S p := ⟨_, hv.subseq hi, hl.1⟩
  exact ⟨i, hz Q hQ ▸ h _ Q (hk.comp hi.tendsto_atTop) hl.1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace
