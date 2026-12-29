module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Regular

/-! The positive-heat projection criterion for the actual critical
plane clock and its magnetic embedding. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Exterior.Heat

open Critical Scaling Filter MeasureTheory Strong
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Light.Plane (clock)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}

theorem magnetic_project
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Light.Index} (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (η : Light.Ultra.Space V Light.Wave.Layer)
    (hheat : ∀ s : ℝ, 0 < s → (clock hν t).evolution V ((s:ℂ)*Complex.I) η ∈
      LinearMap.range (Embedding.physical r hν hS ha hl hn hu hv).toLinearMap)
    {h : space μ}
    (hpair : ∀ x : space μ, inner ℂ (Embedding.physical r hν hS ha hl hn hu hv x) η = inner ℂ x h) :
    ((clock hν t).regular V).orthogonalProjectionOnto η =
      Embedding.magnetic r hν hS ha hl hn hu hv ht he h := by
  apply project_eq (clock hν t) V (Embedding.magnetic r hν hS ha hl hn hu hv ht he) η
  · intro s hs
    obtain ⟨x,hx⟩ := hheat s hs
    exact ⟨x,hx⟩
  · exact hpair

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Exterior.Heat
