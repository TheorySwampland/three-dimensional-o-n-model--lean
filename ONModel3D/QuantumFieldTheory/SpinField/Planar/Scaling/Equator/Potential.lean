module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Intrinsic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit

/-! Intrinsic angular potential for the actual probe-normalized
magnetization. Only subsequential physical data are required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

open Critical NonGaussian
open Selection.Speed (spacing)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {δ : FieldLaw 2 → ℝ} {V : ℕ → ℝ → ℝ → ℝ}

theorem probe_shift (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    Shift (law ν S (probeUnit ν S p) ∘ spacing) (clusterLaws ν S p) (Orbit.timeAct p) := by
  intro t P _ ht hY s
  exact Orbit.tendsto_timeAct hν hS hp ht hY (tendsto_const_nhds (x := s))

/-- A single bounded potential is determined on the cluster set. It
controls every compact pair of time labels, in the order of limits
where the lattice spacing is sent to zero first. -/
theorem probe_bounded (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0)
    (h : Input (law ν S (probeUnit ν S p) ∘ spacing) (clusterLaws ν S p)
      (Orbit.timeAct p) δ V) :
    ∃ (m : FieldLaw 2 → ℝ) (C : ℝ), Increment (clusterLaws ν S p) (Orbit.timeAct p) m δ ∧
      PairLimit (law ν S (probeUnit ν S p) ∘ spacing) (clusterLaws ν S p) (Orbit.timeAct p) m V ∧
      UpperSemicontinuousOn m (clusterLaws ν S p) ∧
      (∀ P ∈ clusterLaws ν S p, |m P| ≤ C) ∧
      (∀ P ∈ clusterLaws ν S p, ∀ a b : ℝ,
        |Real.pi * ∫ t in a..b, δ (Orbit.timeAct p t P)| ≤ C + C) ∧
      ∀ m' δ', Increment (clusterLaws ν S p) (Orbit.timeAct p) m' δ' →
        PairLimit (law ν S (probeUnit ν S p) ∘ spacing) (clusterLaws ν S p)
          (Orbit.timeAct p) m' V → EqOn m m' (clusterLaws ν S p) := by
  obtain ⟨D, E, C, hc⟩ := h
  have hy := probe_trajectory hν hS hp
  obtain ⟨m, hi, hv, hu, hb⟩ := hc.intrinsic hy (probe_shift hν hS hp)
    (fun _ hP => Orbit.timeAct_zero hν hS hp hP)
  exact ⟨m, C, hi, hv, hu, hb, fun _ hP => total hi hb hP,
    fun _ _ hi' hv' => unique hy hi hv hi' hv'⟩

/-- Joint input for the angular table and the invariant-measure argument. -/
theorem probe (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0)
    (h : Input (law ν S (probeUnit ν S p) ∘ spacing) (clusterLaws ν S p)
      (Orbit.timeAct p) δ V) :
    ∃ m, Increment (clusterLaws ν S p) (Orbit.timeAct p) m δ ∧
      PairLimit (law ν S (probeUnit ν S p) ∘ spacing) (clusterLaws ν S p) (Orbit.timeAct p) m V ∧
      UpperSemicontinuousOn m (clusterLaws ν S p) := by
  obtain ⟨m, _, hi, hv, hu, _⟩ := probe_bounded hν hS hp h
  exact ⟨m, hi, hv, hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
