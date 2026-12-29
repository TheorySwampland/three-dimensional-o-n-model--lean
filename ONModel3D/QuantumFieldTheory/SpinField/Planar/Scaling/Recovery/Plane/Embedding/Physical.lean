module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Lattice

/-! The magnetic representation in the two successive ultraproducts.
The second ultrafilter refines the common layer mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Embedding

open Critical Scaling Filter MeasureTheory Strong
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Scaling.Equator.Loop.Time.Light.Ultra (sections vector inner_vector)
open scoped Topology ComplexInnerProductSpace

variable {Ξ : Type*} [MeasurableSpace Ξ]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))

variable {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Light.Index} (hv : (V : Filter Light.Index) ≤ Light.mesh U)

include hν hS ha hl hn hu in

theorem inner_lattice (x y : space μ) :
    ⟪vector U (lattice r x),vector U (lattice r y)⟫ = ⟪x,y⟫ :=
  tendsto_nhds_unique (inner_vector U _ _) ((lattice_inner r hν hS ha hl hn x y).mono_left hu)

def whole (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2)) (hu : (U : Filter ℕ) ≤ atTop) :
    space μ →ₗᵢ[ℂ] Light.Ultra.Space U (Light.Plane.family ν) where
  toLinearMap := (vector U).comp (lattice r)
  norm_map' x := by
    change ‖vector U (lattice r x)‖ = ‖x‖
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),inner_lattice r hν hS ha hl hn hu]
    exact (norm_eq_sqrt_re_inner (𝕜 := ℂ) x).symm

theorem whole_apply (x : space μ) :
    whole r hν hS ha hl hn hu x = vector U (lattice r x) := rfl

theorem whole_vacuum :
    whole r hν hS ha hl hn hu (vacuum μ) = vector U (Light.Plane.vacuum ν) := by
  rw [whole_apply,lattice_vacuum]

def physical (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2)) (hu : (U : Filter ℕ) ≤ atTop)
    (hv : (V : Filter Light.Index) ≤ Light.mesh U) :
    space μ →ₗᵢ[ℂ] Light.Ultra.Space V Light.Wave.Layer :=
  (Light.Plane.embed hν hv).comp (whole r hν hS ha hl hn hu)


theorem physical_apply (x : space μ) :
    physical r hν hS ha hl hn hu hv x =
      vector V (Light.Plane.push ν (lattice r x)) :=
  Light.Plane.embed_vector hν hv _

theorem physical_vacuum :
    physical r hν hS ha hl hn hu hv (vacuum μ) = vector V Light.Wave.state := by
  change Light.Plane.embed hν hv (whole r hν hS ha hl hn hu (vacuum μ)) = _
  rw [whole_vacuum,Light.Plane.embed_vacuum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Embedding
end
