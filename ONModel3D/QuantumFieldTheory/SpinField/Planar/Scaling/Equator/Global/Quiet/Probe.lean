module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Closed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Tactic.Linarith

/-! On the probe trajectory the quiet fields form a compact set
containing each of their complete orbit closures. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet

open Filter Set Critical MeasureTheory NonGaussian Orbit
open Selection.Speed (spacing)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {M : ℕ → ℝ → ℝ} {T L w : ℕ → ℝ} {D : ℝ}

theorem probe_closed (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hb : Bounded M) (ht : Window.Transport M T w D)
    (hr : Tendsto (fun i : ℕ => L i - D * i) atTop atTop) :
    IsClosed (centres (law ν S (probeUnit ν S p) ∘ spacing) M T L) := by
  refine centres_closed (probe_trajectory hν hS hp)
    (ProbabilityMeasure.continuous_map (OrderedPhase.continuous_fieldCoordinates (N := 2)))
    ?_ hb ht hr
  exact fun _ _ h => OrderedPhase.fieldLaw_ext_of_coordinates
    (congrArg ProbabilityMeasure.toMeasure h)

theorem centres_compact (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hb : Bounded M) (ht : Window.Transport M T w D)
    (hr : Tendsto (fun i : ℕ => L i - D * i) atTop atTop) :
    IsCompact (centres (law ν S (probeUnit ν S p) ∘ spacing) M T L) :=
  (clusterLaws_compact hν hS hp).of_isClosed_subset
    (probe_closed hν hS hp hb ht hr) (centres_subset (probe_trajectory hν hS hp))

variable {P : FieldLaw 2}

/-- The same level is available after any fixed time translation.
Only the realization of the center and the table indices change. -/
theorem timeAct_mem (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ht : Window.Transport M T w D)
    (hP : P ∈ centres (law ν S (probeUnit ν S p) ∘ spacing) M T (width D))
    (s : ℝ) :
    timeAct p s P ∈ centres (law ν S (probeUnit ν S p) ∘ spacing) M T (width D) := by
  obtain ⟨k, t, q, hk, htt, hl, hw, hY⟩ := hP
  have hu : ∀ᶠ i in atTop, |s| ≤ width D (k i) / 4 := by
    filter_upwards [((large ht.nonneg).comp hk).eventually_ge_atTop (4 * |s|)] with i hi
    change 4 * |s| ≤ width D (k i) at hi
    linarith only [hi]
  obtain ⟨hstart, hflat⟩ := shift (u := fun _ => s) ht hk hl hu hw
  exact ⟨fun i => k i / 2, fun i => t i + s, q, half_tendsto hk,
    tendsto_atTop_add_const_right atTop s htt, hstart, hflat,
    tendsto_timeAct hν hS hp htt hY tendsto_const_nhds⟩

theorem orbit_subset (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hb : Bounded M) (ht : Window.Transport M T w D)
    (hP : P ∈ centres (law ν S (probeUnit ν S p) ∘ spacing) M T (width D)) :
    closure (range fun s => timeAct p s P) ⊆
      centres (law ν S (probeUnit ν S p) ∘ spacing) M T (width D) :=
  closure_minimal (range_subset_iff.mpr (timeAct_mem hν hS hp ht hP))
    (probe_closed hν hS hp hb ht (room ht.nonneg))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet
