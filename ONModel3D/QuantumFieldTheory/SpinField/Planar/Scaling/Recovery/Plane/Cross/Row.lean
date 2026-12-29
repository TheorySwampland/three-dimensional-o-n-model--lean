module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cross.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Extend.Remote

/-! Each finite row in either half-space converges together with its
prediction on the whole time-zero record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cross

open Critical Scaling Filter MeasureTheory
open QFTInfra.Foundation (Point)
open Strong.Magnetic (info)
open Strong.Mesh (field)
open Block.Union.Extend (Match local_read)
open Selection.Letter.Packet.Field.Plane (zeroRecord)
open NonGaussian (betaChi)
open Cell (read Row)
open scoped Topology

local notation "Ω" => SpinConfiguration 2
variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure Ω} {μ : FieldLaw 2}
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {F : ℕ → Ω → Field 2} {U V : Set (Point 2)}

structure Test (_r : Realization ρ ν.toMeasure μ π G F) (X : Field 2 → ℝ) : Prop where
  initial : ∀ n, MemLp (X ∘ F n) 2 ν.toMeasure
  final : MemLp X 2 μ.toMeasure
  direct : Match ρ (fun n ξ => X (F n (π n ξ))) (X ∘ G)
  projected : Match ρ (fun n => ν.toMeasure[X ∘ F n | face] ∘ π n)
    (μ.toMeasure[X | zeroRecord] ∘ G)

theorem row (r : Realization ρ ν.toMeasure μ π G (fun n => field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {b : ℕ → Cut} (hs : Sides U V) (hb : Block.Generates U μ b)
    (j : ℕ) (u : Row j → ℝ) : Test r (u ∘ read b j) := by
  have hi n := Strong.Coupling.row_memLp ν.toMeasure b j u (r.measurable n)
  have hf := Strong.Coupling.row_memLp μ.toMeasure b j u
    (show Measurable (fun ω : Field 2 => ω) from measurable_id)
  have ht := Block.Union.Coupling.row_of_tests
    (F := fun n => field S z (a n) ∘ π n)
    (fun n => (r.measurable n).comp (r.mesh n).measurable)
    r.field.measurable r.field.map_eq hb (fun i => r.limit (b i).test) j u
  have hm := ((measurable_of_finite u).comp (local_read hb j)).stronglyMeasurable
  refine ⟨hi,hf,ht,?_⟩
  exact (r.predict hν hS ha hl hn hs hm.aestronglyMeasurable hf hi
    ⟨hf.comp_measurePreserving r.field,fun n => (hi n).comp_measurePreserving (r.mesh n),ht⟩).limit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cross
end
