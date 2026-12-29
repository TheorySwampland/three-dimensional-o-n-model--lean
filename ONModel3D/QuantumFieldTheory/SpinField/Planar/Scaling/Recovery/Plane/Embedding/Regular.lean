module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Level.Strong
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Local

/-! The magnetic space is contained in the physical finite-energy
closure. This assertion makes no density assumption about magnetic
vectors in the full physical space. -/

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

open QFTInfra.Foundation (Point)
open UniqueCFT.Entropy.Kosaki (complexVector realPart imagPart complexVector_parts)
open Light.Plane (clock)

variable {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Light.Index} (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

theorem strong {v : ℕ → Point 2} (hv : Tendsto v atTop (𝓝 0)) (x : Lp ℂ 2 μ.toMeasure) :
    Tendsto (fun n => pull (stationary hν hS ha hl (v n)) x) atTop (𝓝 x) := by
  have hm := stationary hν hS ha hl
  have h (y : Lp ℝ 2 μ.toMeasure) :
      Tendsto (fun n => pull (hm (v n)) (complexVector y)) atTop (𝓝 (complexVector y)) := by
    simp only [pull_complexVector]
    exact ((Complex.ofRealCLM.compLpL 2 μ.toMeasure).continuous.tendsto _).comp
      (Level.strong hm hv y)
  have ht := (h (realPart x)).add ((h (imagPart x)).const_smul Complex.I)
  simpa only [← map_smul,← map_add,complexVector_parts] using ht

theorem translation_limit {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) (x : space μ) :
    Tendsto (fun n => translation hν hS ha hl (Pi.single 0 (s n)) x)
      atTop (𝓝 x) := by
  have ht : Tendsto (fun n => (Pi.single 0 (s n) : Point 2)) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    by_cases hi : i = 0
    · simpa [hi] using hs
    simp [Pi.single_eq_of_ne hi]

  have hc := ((project μ).continuous.tendsto _).comp (strong hν hS ha hl ht x.val)
  rw [show project μ x.val = x from
    Subtype.ext (Submodule.starProjection_eq_self_iff.mpr x.property)] at hc
  exact hc

include ht he in
theorem regular (x : space μ) :
    physical r hν hS ha hl hn hu hv x ∈ (clock hν t).regular V := by
  have hx := ((physical r hν hS ha hl hn hu hv).continuous.tendsto _).comp
    (translation_limit hν hS ha hl Local.width_tendsto x)
  refine ((clock hν t).regular_closed V).mem_of_tendsto hx (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply,← heat r hν hS ha hl hn hu hv ht he (Local.width_pos n)]
  exact (clock hν t).evolution_mem V (by simpa using Local.width_pos n) _

def magnetic (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹) :
    space μ →ₗᵢ[ℂ] ↥((clock hν t).regular V) where
  toLinearMap := (physical r hν hS ha hl hn hu hv).toLinearMap.codRestrict _
    (regular r hν hS ha hl hn hu hv ht he)
  norm_map' := (physical r hν hS ha hl hn hu hv).norm_map

theorem magnetic_vacuum :
    (magnetic r hν hS ha hl hn hu hv ht he (vacuum μ)).val = vector V Light.Wave.state :=
  physical_vacuum r hν hS ha hl hn hu hv

theorem magnetic_heat {s : ℝ} (hs : 0 < s) (x : space μ) :
    (clock hν t).dynamics V ((s:ℂ)*Complex.I) (magnetic r hν hS ha hl hn hu hv ht he x) =
      magnetic r hν hS ha hl hn hu hv ht he (translation hν hS ha hl (Pi.single 0 s) x) := by
  apply Subtype.ext
  rw [(clock hν t).dynamics_apply V (by simpa using hs.le)]
  exact heat r hν hS ha hl hn hu hv ht he hs x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Embedding
end
