module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Spin.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Cube.Average.Criteria
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Rank

/-! The internally and spatially invariant magnetic sector.
The preparations contract all spin labels and average the full cube
group. Detection holds on the entire sector, at every heat energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial

open Critical MeasureTheory
open NonGaussian (betaChi)
open Thermal
open Thermal.Crossing (Spectrum)
open Selection.Threshold Selection.Threshold.Transport
open Stress Stress.Insertion.Radial
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest}
    {Δ : ↥(clusterLaws ν S p) → ℝ} {σ : ↥(clusterLaws ν S p) → Spectrum}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (d : ∀ x : ↥(clusterLaws ν S p), Bond.Radial x.val (Δ x) (σ x))

def symmetric (x : ↥(clusterLaws ν S p)) : Submodule ℝ (H d x) :=
  Spin.fixed d x ⊓ Cube.fixed hν hS hp d x

def template (x : ↥(clusterLaws ν S p)) (i : Spin.Test) : H d x :=
  Cube.averaged d (Spin.prepare d) Spin.move x i

include hν hS hp d

theorem template_mem (x : ↥(clusterLaws ν S p)) (i : Spin.Test) :
    template d x i ∈ symmetric hν hS hp d x :=
  Cube.cyclic_averaged hν hS hp d (Spin.prepare d) Spin.move
    (Spin.cyclic_le d hν hS hp) (Spin.move_prepare d hν hS hp) x
    (Cut.initial_mem (step d x) _ i)

theorem symmetric_separated (x : ↥(clusterLaws ν S p)) {v : H d x}
    (hv : v ∈ symmetric hν hS hp d x) (hz : ∀ i, ⟪template d x i,v⟫_ℝ = 0) : v = 0 := by
  refine Spin.separated d x hv.1 (fun i => ?_)
  have h := hz i
  rw [template, Cube.averaged_eq hν hS hp d _ _ (Spin.move_prepare d hν hS hp),
    Cube.inner_average hν hS hp d x _ hv.2] at h
  exact h

theorem cyclic_symmetric (x : ↥(clusterLaws ν S p)) :
    Cut.cyclic (step d x) (template d x) ≤ symmetric hν hS hp d x :=
  Cube.cyclic_averaged hν hS hp d (Spin.prepare d) Spin.move
    (Spin.cyclic_le d hν hS hp) (Spin.move_prepare d hν hS hp) x

theorem template_gram (n : ℕ) (i j : Spin.Test) :
    Continuous (fun x => ⟪(step d x ^ n) (template d x i), template d x j⟫_ℝ) :=
  Cube.gram_averaged d (Spin.prepare d) Spin.move
    (fun k s t => gram d hν hS hp k s.raw t.raw) n i j

/-- Local constancy on an open dense set holds for the actual
symmetric magnetic sector. Neither nonmagnetic energies nor a
continuous choice of eigenvectors enter the argument. -/
theorem symmetric_regular (hb : Bond.Recovers ν hS p) (ht : Current.BoundedTwist) :
    let m := count d (symmetric hν hS hp d)
    Dense {x | ∀ᶠ y in 𝓝 x, m y = m x} :=
  sectors d hν hp hb ht (template d) (template_gram hν hS hp d)
    (cyclic_symmetric hν hS hp d)
    (fun x _ hv => symmetric_separated hν hS hp d x hv.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial
end
