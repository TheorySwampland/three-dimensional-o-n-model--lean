module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Local.Cylinder

/-! Magnetic time-zero readings inside the physical vacuum sector.
The inclusion preserves the vacuum and uses no local duality
or identification of the subspace with the full physical space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Embedding

open Critical Scaling Strong Filter MeasureTheory
open Scaling.Equator.Loop.Time
open NonGaussian (betaChi)
open UniqueCFT.Entropy.Kosaki (complexVector realPart imagPart complexVector_parts)
open scoped Topology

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

theorem projected_real (x : Lp ℝ 2 μ.toMeasure) :
    magnetic r hν hS ha hl hn hu hv ht he (project μ (complexVector x)) ∈
      Light.Plane.physical hν hv (ht.mono_left hu) := by
  have hc : Continuous (fun y : Lp ℝ 2 μ.toMeasure =>
      magnetic r hν hS ha hl hn hu hv ht he (project μ (complexVector y))) :=
    (magnetic r hν hS ha hl hn hu hv ht he).continuous.comp
      ((project μ).continuous.comp (Complex.ofRealCLM.compLpL 2 μ.toMeasure).continuous)
  have hs := (Light.Plane.physical_closed hν hv (ht.mono_left hu)).preimage hc
  exact closure_minimal (fun y hy => Local.cylinder r hν hS ha hl hn hu hv ht he y hy)
    hs (Transport.total μ x)

theorem magnetic_mem (x : space μ) :
    magnetic r hν hS ha hl hn hu hv ht he x ∈
      Light.Plane.physical hν hv (ht.mono_left hu) := by
  have hx : project μ (complexVector (realPart x.val) +
      Complex.I • complexVector (imagPart x.val)) = x := by
    rw [complexVector_parts]
    exact Subtype.ext (Submodule.starProjection_eq_self_iff.mpr x.property)
  rw [← hx]
  rw [map_add,map_add,map_smul,map_smul]
  exact Submodule.add_mem _ (projected_real r hν hS ha hl hn hu hv ht he _)
    (Submodule.smul_mem _ _ (projected_real r hν hS ha hl hn hu hv ht he _))

def sector (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹) :
    space μ →ₗᵢ[ℂ] ↥(Light.Plane.physical hν hv (ht.mono_left hu)) where
  toLinearMap := (magnetic r hν hS ha hl hn hu hv ht he).toLinearMap.codRestrict _
    (magnetic_mem r hν hS ha hl hn hu hv ht he)
  norm_map' := (magnetic r hν hS ha hl hn hu hv ht he).norm_map

theorem sector_apply (x : space μ) :
    (sector r hν hS ha hl hn hu hv ht he x).val = magnetic r hν hS ha hl hn hu hv ht he x := rfl

theorem sector_vacuum :
    sector r hν hS ha hl hn hu hv ht he (vacuum μ) =
      Light.Plane.vacuumPhysical hν hv (ht.mono_left hu) :=
  Subtype.ext (Subtype.ext (magnetic_vacuum r hν hS ha hl hn hu hv ht he))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Embedding
end
