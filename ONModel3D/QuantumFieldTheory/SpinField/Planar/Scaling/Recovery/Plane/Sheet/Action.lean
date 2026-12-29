module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Read

/-! Strong action on the common coupling identifies a whole-plane operator on the magnetic subspace of the physical Hilbert space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet

open Critical Scaling Strong Filter MeasureTheory
open Recovery.Plane.Embedding
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open scoped Topology ComplexInnerProductSpace

open Light.Ultra (operator vector operator_vector)
open Light.Plane (Whole placement)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Light.Index} (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

theorem sector_placement (x : space μ) :
    placement hν hv (ht.mono_left hu) (sector r hν hS ha hl hn hu hv ht he x) =
      Light.Plane.embed hν hv (whole r hν hS ha hl hn hu x) := rfl

theorem read_of_limit {B : ℕ → Whole ν →L[ℂ] Whole ν} (hB : ∀ n, ‖B n‖ ≤ 1)
    {x y : space μ} (hxy : Tendsto (fun n => insert (r.mesh n) face_le (B n
      ((lattice r x).val n))) atTop (𝓝 (Embedding.pull r.field y.val))) :
    read hν hv (ht.mono_left hu) hB (sector r hν hS ha hl hn hu hv ht he x) =
      sector r hν hS ha hl hn hu hv ht he y := by
  apply read_apply hν hv (ht.mono_left hu) hB
    (sector_placement r hν hS ha hl hn hu hv ht he x)
    (sector_placement r hν hS ha hl hn hu hv ht he y)
  rw [whole_apply,operator_vector,whole_apply]
  exact equal_vector r hu hxy (lattice_limit r hν hS ha hl hn y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet
end
