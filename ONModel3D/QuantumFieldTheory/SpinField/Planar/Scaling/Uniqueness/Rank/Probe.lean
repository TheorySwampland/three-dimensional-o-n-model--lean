module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport.Source

/-! Obtain a dense set of locally constant multiplicity directly from
finite probe moments and detection of the cubic magnetic level. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank

open Critical MeasureTheory NonGaussian Selection.Threshold
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {X I : Type*} [TopologicalSpace X] {Q : X → ↥(clusterLaws ν S p)}
    {F : X → Fiber} {u : ∀ x, I → (F x).E}

theorem window (h : Transport.Source Q F u)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Continuous Q) : Nonempty (Window F (ℕ × I)) := by
  obtain ⟨w,hw⟩ := h.table hν hS hp hQ
  exact ⟨⟨w,Transport.Cut.offset (fun x => (F x).heat) (Real.exp (-3)),
    hw.finite,hw.gram,hw.shifted,hw.kernel⟩⟩

theorem regular [BaireSpace X] (h : Transport.Source Q F u)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Continuous Q) : Dense {x | Regular F x} := by
  obtain ⟨w⟩ := window h hν hS hp hQ
  exact w.regular

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank
