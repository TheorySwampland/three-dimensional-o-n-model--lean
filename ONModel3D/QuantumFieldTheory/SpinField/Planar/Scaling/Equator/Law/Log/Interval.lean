module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Log.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace

/-! The exact interval of subsequential long-window exponents of the
original lattice susceptibility. Both endpoints are realized by fixed
laws. Interior slopes need only be realized by pairs of radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law

open Critical Critical.Interaction MeasureTheory NonGaussian Orbit Set

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {m δ D : FieldLaw 2 → ℝ} {r : ℝ}

theorem longPowers_interval (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hi : Increment (clusterLaws ν S p) (timeAct p) m δ)
    (hu : UpperSemicontinuousOn m (clusterLaws ν S p))
    (a : Axis (clusterLaws ν S p) (timeAct p) δ D r) :
    let F := fixed (clusterLaws ν S p) (timeAct p)
    ∃ P ∈ F, ∃ Q ∈ F, (∀ μ ∈ F, dimension p μ ∈ Icc (dimension p Q) (dimension p P)) ∧
      longPowers ν = Icc (3 - 2 * dimension p P) (3 - 2 * dimension p Q) := by
  have := OrderedPhase.fieldLaw_t2Space 2
  have hn := (probe_evolution hν hS hp hi hu).fixed_nonempty
    (clusterLaws_compact hν hS hp) (cluster_nonempty hν hS hp) a
  obtain ⟨Q, hQ, P, hP, he⟩ := dimension_extrema hν hS hp hn
  refine ⟨P, hP, Q, hQ, he, Set.Subset.antisymm ?_ (fun _ h =>
    mem_longPowers hν hS hp hP hQ h.1 h.2)⟩
  intro d hd
  have hl := Log.slope_le hν hS hp hi hu a (c := -1) (B := -(3 - 2 * dimension p P))
    (fun μ hμ => by linarith only [(he μ hμ).2]) hd
  have hh := Log.slope_le hν hS hp hi hu a (c := 1) (B := 3 - 2 * dimension p Q)
    (fun μ hμ => by linarith only [(he μ hμ).1]) hd
  exact ⟨by linarith, by linarith⟩

theorem longPowers_axis (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hi : Increment (clusterLaws ν S p) (timeAct p) m δ)
    (hu : UpperSemicontinuousOn m (clusterLaws ν S p))
    (hr : 0 < r) (hc : ContinuousOn D (clusterLaws ν S p))
    (hm : ∀ P ∈ equality (clusterLaws ν S p) (timeAct p) δ, D P ≤ D (timeAct p r P))
    (he : ∀ P ∈ equality (clusterLaws ν S p) (timeAct p) δ, D (timeAct p r P) = D P →
      Scales P ((3 - D P) / 2)) :
    let F := fixed (clusterLaws ν S p) (timeAct p)
    ∃ P ∈ F, ∃ Q ∈ F, IsMinOn D F P ∧ IsMaxOn D F Q ∧ longPowers ν = Icc (D P) (D Q) := by
  have a := axis_of_scales hν hS hp hr hc hm fun P hP h => ⟨_, he P hP h⟩
  obtain ⟨P, hP, Q, hQ, hbound, hI⟩ := longPowers_interval hν hS hp hi hu a
  have h {μ} (hμ : μ ∈ fixed (clusterLaws ν S p) (timeAct p)) := axis_reading hν hS hp hi he hμ
  refine ⟨P, hP, Q, hQ, ?_, ?_, ?_⟩
  · intro μ hμ
    change D P ≤ D μ
    rw [h hP, h hμ]
    linarith only [(hbound μ hμ).2]
  · intro μ hμ
    change D μ ≤ D Q
    rw [h hQ, h hμ]
    linarith only [(hbound μ hμ).1]
  · rw [h hP, h hQ]
    exact hI

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law
