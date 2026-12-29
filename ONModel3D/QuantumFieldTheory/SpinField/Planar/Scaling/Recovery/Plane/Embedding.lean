module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Time

/-! The magnetic time-zero Hilbert space embeds isometrically in the
physical vacuum Hilbert space and intertwines positive heat evolution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Embedding

open Critical Scaling Strong Filter MeasureTheory
open Scaling.Equator.Loop.Time
open NonGaussian (betaChi)
open scoped Topology ComplexInnerProductSpace

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
variable [IsProbabilityMeasure ρ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Light.Index} (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

def j (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹) :
    space μ →ₗᵢ[ℂ] Light.Plane.Hilbert hν hv (ht.mono_left hu) :=
  (Light.Plane.identify hν hv (ht.mono_left hu)).symm.toLinearIsometry.comp
    (sector r hν hS ha hl hn hu hv ht he)

theorem j_inject (x : space μ) :
    Light.Plane.inject hν hv (ht.mono_left hu) (j r hν hS ha hl hn hu hv ht he x) =
      magnetic r hν hS ha hl hn hu hv ht he x := rfl

theorem j_realize (x : space μ) :
    Light.Plane.realize hν hv (ht.mono_left hu) (j r hν hS ha hl hn hu hv ht he x) =
      physical r hν hS ha hl hn hu hv x := rfl

theorem j_vacuum :
    j r hν hS ha hl hn hu hv ht he (vacuum μ) = Light.Plane.origin hν hv (ht.mono_left hu) :=
  congrArg (Light.Plane.identify hν hv (ht.mono_left hu)).symm
    (sector_vacuum r hν hS ha hl hn hu hv ht he)

theorem j_heat {s : ℝ} (hs : 0 < s) (x : space μ) :
    Light.Plane.time hν hv (ht.mono_left hu) ((s:ℂ)*Complex.I)
        (j r hν hS ha hl hn hu hv ht he x) =
      j r hν hS ha hl hn hu hv ht he (translation hν hS ha hl (Pi.single 0 s) x) := by
  apply (Light.Plane.inject hν hv (ht.mono_left hu)).injective
  rw [← Light.Plane.inject_time hν hv (ht.mono_left hu) (by simpa using hs.le), j_inject,
    j_inject, magnetic_heat r hν hS ha hl hn hu hv ht he hs]

theorem j_heat_inner {s : ℝ} (hs : 0 < s) (x y : space μ) :
    ⟪j r hν hS ha hl hn hu hv ht he y,
      Light.Plane.time hν hv (ht.mono_left hu) ((s:ℂ)*Complex.I)
        (j r hν hS ha hl hn hu hv ht he x)⟫ =
      ⟪y.val,pull (stationary hν hS ha hl (Pi.single 0 s)) x.val⟫ := by
  rw [j_heat r hν hS ha hl hn hu hv ht he hs,LinearIsometry.inner_map_map]
  exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left y _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Embedding
end
