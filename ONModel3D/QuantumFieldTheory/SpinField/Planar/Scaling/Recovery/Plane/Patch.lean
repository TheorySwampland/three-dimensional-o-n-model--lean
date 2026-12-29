module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union

/-! A moving observation transports the conditional mean when every
strongly convergent input has a strongly convergent projection on
the same coupling. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane

open Critical Scaling Filter MeasureTheory
open NonGaussian (betaChi)
open Strong
open Selection.Letter.Packet.Field.Plane (zeroRecord)
open Separation.Transfer (Square)
open scoped Topology

variable {Ξ Ω : Type*} [MeasurableSpace Ξ] [m : MeasurableSpace Ω]

structure ProjectionTransport {E : Type*} [w : MeasurableSpace E] (ρ : Measure Ξ) (ν : Measure Ω) (μ : Measure E)
    (π : ℕ → Ξ → Ω) (G : Ξ → E) (D : ℕ → MeasurableSpace Ω)
    (J : MeasurableSpace E) : Prop where
  le : ∀ n, D n ≤ m
  limit : J ≤ w
  project : ∀ {X : E → ℝ} {Z : ℕ → Ω → ℝ},
    MemLp X 2 μ → (∀ n, MemLp (Z n) 2 ν) →
    Square ρ (fun n => Z n ∘ π n) (X ∘ G) →
    Square ρ (fun n => ν[Z n | D n] ∘ π n) (μ[X | J] ∘ G)

abbrev Transports (ρ : Measure Ξ) (ν : Measure Ω) (μ : FieldLaw 2)
    (π : ℕ → Ξ → Ω) (G : Ξ → Field 2) (D : ℕ → MeasurableSpace Ω) :=
  ProjectionTransport ρ ν μ.toMeasure π G D

open QFTInfra.Foundation (Point)
open Strong.Magnetic (info info_le)
open Selection.Letter.Packet.Field.Plane (zeroRecord_le)

variable {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))

include r hν hS ha hl hn

theorem Realization.plane :
    Transports ρ ν.toMeasure μ π G (fun _ => face) zeroRecord :=
  ⟨fun _ => face_le,zeroRecord_le,fun hx hz h => r.forecast hν hS ha hl hn hx hz h⟩

theorem Realization.boxes {I : Type} [Fintype I] {D : I → Set (Point 2)}
    (hd : ∀ i, Block.Unit.Rectangular (D i))
    (he : Pairwise fun i j => Disjoint (closure (D i)) (closure (D j))) :
    Transports ρ ν.toMeasure μ π G
      (fun n => ⨆ i, Cell.information (location (a n) ⁻¹' D i)) (info (⋃ i, D i)) := by
  refine ⟨fun n => Block.Union.information_le _,info_le _,?_⟩
  intro X Z hx hz h
  refine ⟨(hx.condExp one_le_two).comp_measurePreserving r.field,
    fun n => ((hz n).condExp one_le_two).comp_measurePreserving (r.mesh n),?_⟩
  exact Block.Union.strong hν hS ha hl hn hd he (fun n => (r.mesh n).measurable)
    (fun n => (r.mesh n).map_eq) r.field.measurable r.field.map_eq r.limit hx hz h.limit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane
