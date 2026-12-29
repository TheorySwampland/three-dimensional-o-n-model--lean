module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Realization
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Bounded

/-! # Reflected cylinders on the same field realization -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sample

open Critical MeasureTheory Scaling Strong
open Selection.Letter.Packet.Field Selection.Letter.Packet.Field.Plane
open Separation.Transfer (Square)
open QFTInfra.Foundation (Point)

theorem measurable_mirror : Measurable zeroMirror :=
  Annulus.measurable_transform reflect

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    {U : Set (Point 2)} {X : Field 2 → ℝ}

theorem reflected (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (_hS : IsRawField S) (h : Strong.Exterior.Cylinder U X) :
    Square ρ (fun n => (X ∘ zeroMirror) ∘ Mesh.field S z (a n) ∘ π n) ((X ∘ zeroMirror) ∘ G) := by
  have hm (n : ℕ) := measurable_mirror.comp ((r.measurable n).comp (r.mesh n).measurable)
  have hg := measurable_mirror.comp r.field.measurable
  refine ⟨h.memLp_comp ρ hg,fun n => h.memLp_comp ρ (hm n),h.converges hm hg ?_⟩
  intro f
  simp only [Function.comp_apply,zeroMirror_apply]
  exact r.limit _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sample
