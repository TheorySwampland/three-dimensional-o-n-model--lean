module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Information
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Exterior.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Unit.Family

/-! A finite cylinder supported off a closed union reads a compact
spin set disjoint from the closure of every member. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union

open Critical Filter MeasureTheory Scaling QFTInfra.Foundation
open Strong.Magnetic (info)
open Strong.Mesh (field)
open Strong.Exterior (Cylinder)
open scoped Topology

variable {I : Type} {D : I → Set (Point 2)} {U : Set (Point 2)}
    {Y : Field 2 → ℝ} {S : LatticeFamily}

theorem support (hY : Cylinder U Y) :
    ∃ E : Set (Point 2), IsCompact E ∧ E ⊆ U ∧ Measurable[info E] Y := by
  obtain ⟨s,P,rfl⟩ := hY
  let E := ⋃ f : ↥s, tsupport ⇑f.val.val
  refine ⟨E,isCompact_iUnion fun f => f.val.property.1,
    Set.iUnion_subset fun f => f.val.property.2,?_⟩
  apply P.continuous.measurable.comp
  let _ : MeasurableSpace (Field 2) := info E
  exact Measurable.of_eval fun f => Strong.Magnetic.evaluate f.val.property.1
    (Set.subset_iUnion (fun g : ↥s => tsupport ⇑g.val.val) f)

theorem remote (hS : IsRawField S) (z : Spacing → Spacing)
    (hY : Cylinder (closure (⋃ i, D i))ᶜ Y) :
    ∃ E : Set (Point 2), (∀ i, Disjoint (closure (D i)) (closure E)) ∧
      ∀ a : Spacing, DependsOn (Y ∘ field S z a) (location a ⁻¹' E) := by
  obtain ⟨E,hE,he,hy⟩ := support hY
  refine ⟨E,fun i => ?_,fun a => Strong.Magnetic.local_lattice hS z a hy⟩
  rw [hE.isClosed.closure_eq]
  exact Set.disjoint_left.mpr fun _ hx h => he h (closure_mono (Set.subset_iUnion D i) hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union
