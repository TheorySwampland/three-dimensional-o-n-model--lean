module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Complete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Boundary.Plane

/-! The two magnetic observations off a negligible boundary
generate the full limiting field up to null sets. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union

open Critical NonGaussian Filter MeasureTheory Scaling QFTInfra.Foundation
open Strong.Magnetic (info)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (h : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))

include hν hS ha h hμ

theorem whole {U : Set (Point 2)} (ho : IsOpen U) (hf : volume (frontier U) = 0)
    {X : Field 2 → ℝ} (hX : MemLp X 2 μ.toMeasure) :
    ∃ Y : Field 2 → ℝ, Measurable[info U ⊔ info (closure U)ᶜ] Y ∧
      X =ᵐ[μ.toMeasure] Y :=
  complete (Boundary.evaluate hν hS ha h hμ ho hf) hX

theorem records {I : Type} [Finite I] {D : I → Set (Point 2)}
    (hd : ∀ i, Unit.Rectangular (D i)) {X : Field 2 → ℝ} (hX : MemLp X 2 μ.toMeasure) :
    ∃ Y : Field 2 → ℝ, Measurable[info (⋃ i, D i) ⊔ info (closure (⋃ i, D i))ᶜ] Y ∧
      X =ᵐ[μ.toMeasure] Y :=
  whole hν hS ha h hμ (isOpen_iUnion fun i => (hd i).open_set) (Boundary.Plane.null hd) hX

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union
