module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Dimension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Continuity
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace

/-! Restrict the stationary argument to the actual probe cluster set.
The fixed set is compact and the exponent is continuous there before
one identifies any two of its laws. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law

open Critical MeasureTheory NonGaussian Orbit Set
open Selection.Speed (spacing)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {m δ : FieldLaw 2 → ℝ}

theorem probe_evolution (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hi : Increment (clusterLaws ν S p) (timeAct p) m δ)
    (hu : UpperSemicontinuousOn m (clusterLaws ν S p)) :
    Evolution (clusterLaws ν S p) (timeAct p) m δ where
  toIncrement := hi
  zero := fun _ hP => timeAct_zero hν hS hp hP
  add := fun _ hP => timeAct_add hν hS hp hP
  continuous := continuousOn_timeAct hν hS hp
  upper := hu

theorem fixed_compact (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) : IsCompact (fixed (clusterLaws ν S p) (timeAct p)) := by
  have := OrderedPhase.fieldLaw_t2Space 2
  have hc := clusterLaws_compact hν hS hp
  exact hc.of_isClosed_subset
    (Evolution.fixed_closed (continuousOn_timeAct hν hS hp) hc.isClosed) fun _ hP => hP.1

theorem continuousOn_dimension (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) : ContinuousOn (dimension p) (clusterLaws ν S p) :=
  ((continuousOn_gain hν hS hp (spacing 1)).log fun _ hP =>
    (gain_pos hp (cluster_unit hν hS hp hP).1 _).ne').neg

/-- The largest and smallest dimensions on the fixed set are attained
by actual full vector laws. -/
theorem dimension_extrema (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hn : (fixed (clusterLaws ν S p) (timeAct p)).Nonempty) :
    ∃ A ∈ fixed (clusterLaws ν S p) (timeAct p), ∃ B ∈ fixed (clusterLaws ν S p) (timeAct p),
      ∀ P ∈ fixed (clusterLaws ν S p) (timeAct p),
        dimension p P ∈ Icc (dimension p A) (dimension p B) := by
  have hc := fixed_compact hν hS hp
  have hd : ContinuousOn (dimension p) (fixed (clusterLaws ν S p) (timeAct p)) :=
    (continuousOn_dimension hν hS hp).mono fun _ hP => hP.1
  obtain ⟨A, hA, ha⟩ := hc.exists_isMinOn hn hd
  obtain ⟨B, hB, hb⟩ := hc.exists_isMaxOn hn hd
  exact ⟨A, hA, B, hB, fun _ hP => ⟨ha hP, hb hP⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law
