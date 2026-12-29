module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Heat

/-! A unit spherical-source vector on the same physical sector, with
its actual heat matrix elements. Both source strengths are arbitrary
and both preparations use the given realization of the probe law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere

open Critical Critical.Interaction MeasureTheory Filter Recovery.Strong
open NonGaussian (betaChi)
open Recovery.Plane (Realization)
open Recovery.Plane.Embedding (j j_heat_inner j_vacuum)
open Loop.Time
open scoped Topology ComplexInnerProductSpace

def vector {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    [IsProbabilityMeasure ρ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing} {Δ : ℝ}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 μ)) (hs : Scales μ Δ)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Light.Index} (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹) (T : ℝ) :
    Light.Plane.Hilbert hν hv (ht.mono_left hu) :=
  let hμ : μ ∈ clusterLaws ν S p := ⟨a,ha,hl⟩
  let hn := law_ne_zero_of_second (cluster_unit hν hS hp hμ).2
  j r hν hS ha hl hn hu hv ht he (source hν hS hp hμ hs T)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    [IsProbabilityMeasure ρ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing} {Δ : ℝ}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 μ)) (hs : Scales μ Δ)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Light.Index} (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

theorem vector_zero :
    vector r hν hS hp ha hl hs hu hv ht he 0 = Light.Plane.origin hν hv (ht.mono_left hu) := by
  have hμ : μ ∈ clusterLaws ν S p := ⟨a,ha,hl⟩
  have hn := law_ne_zero_of_second (cluster_unit hν hS hp hμ).2
  dsimp only [vector]
  rw [source_zero hν hS hp hμ hs,j_vacuum r hν hS ha hl hn hu hv ht he]

theorem vector_norm (T : ℝ) : ‖vector r hν hS hp ha hl hs hu hv ht he T‖ = 1 := by
  dsimp only [vector]
  rw [LinearIsometry.norm_map]
  exact source_norm hν hS hp ⟨a,ha,hl⟩ hs T

theorem vector_heat (T T' : ℝ) {s : ℝ} (hs' : 0 < s) :
    let hμ : μ ∈ clusterLaws ν S p := ⟨a,ha,hl⟩
    let F := freeEnergy hν hS hp hμ hs
    let Z := split (calibrate hν hS hp hμ hs).2.1 T T' (Pi.single 0 s)
    ⟪vector r hν hS hp ha hl hs hu hv ht he T,
      Light.Plane.time hν hv (ht.mono_left hu) ((s:ℂ)*Complex.I)
        (vector r hν hS hp ha hl hs hu hv ht he T')⟫ =
      Complex.ofReal (Real.exp (-(F T + F T')/2) * ∫ ω, Real.exp (Z ω) ∂μ.toMeasure) := by
  have hμ : μ ∈ clusterLaws ν S p := ⟨a,ha,hl⟩
  have hn := law_ne_zero_of_second (cluster_unit hν hS hp hμ).2
  have h := calibrate hν hS hp hμ hs
  dsimp only [vector]
  rw [j_heat_inner r hν hS ha hl hn hu hv ht he hs']
  exact state_moved hν hS ha hl hn h.2.1 h.2.2 h.1 T T'
    (v := Pi.single 0 s) (by simpa using hs'.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere
end
