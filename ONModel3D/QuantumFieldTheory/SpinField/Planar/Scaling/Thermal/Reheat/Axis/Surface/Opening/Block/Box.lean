module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Union
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Transport

/-! Projection transport for a finite family of rectangles
with disjoint closures, including an exterior observation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening

open Critical MeasureTheory QFTInfra.Foundation
open Planar.Recovery (location)
open Recovery.Strong.Magnetic (info info_le)
open Recovery.Block.Unit (Rectangular)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2} {μ : FieldLaw 2}
    {S : LatticeFamily} {b : ℕ → Length.Band} {a z : ℕ → Spacing}

theorem boxes (r : Realization ρ b μ π G
    (fun n => Recovery.Strong.Mesh.field S (fun _ => z n) (a n)))
    (hS : IsRawField S) (h : Reheat.Realization S b a z μ)
    {I : Type} [Fintype I] {D : I → Set (Point 2)}
    (hd : ∀ i, Rectangular (D i))
    (he : Pairwise fun i j => Disjoint (closure (D i)) (closure (D j))) :
    Transports ρ b μ π G
      (fun n => ⨆ i, Recovery.Cell.information (location (a n) ⁻¹' D i)) (info (⋃ i, D i)) := by
  refine ⟨fun _ => Recovery.Block.Union.information_le _, info_le _, ?_⟩
  intro X Z hx hz he'
  refine ⟨(hx.condExp one_le_two).comp_measurePreserving r.field,
    fun n => ((hz n).condExp one_le_two).comp_measurePreserving (r.mesh n), ?_⟩
  exact Block.Union.strong hS h hd he (fun n => (r.mesh n).measurable)
    (fun n => (r.mesh n).map_eq) r.field.measurable r.field.map_eq r.limit hx hz he'.limit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening
