module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Symmetric
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Gap

/-!
# The actual symmetric heat family at a cluster law

The common symmetry conditions define a closed subspace. Its dense
preparations are finite combinations of cubic averages of spin words.
The full upper spectral gap follows from the physical radial expansion.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection

open Critical MeasureTheory Set Module Filter
open NonGaussian (betaChi)
open Thermal
open Thermal.Crossing (Spectrum)
open Selection.Threshold Selection.Threshold.Transport
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Δ : ↥(clusterLaws ν S p) → ℝ}
    {σ : ↥(clusterLaws ν S p) → Spectrum}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (d : ∀ x : ↥(clusterLaws ν S p), Bond.Radial x.val (Δ x) (σ x))
    (hb : Bond.Recovers ν hS p) (ht : Current.BoundedTwist)
    (x : ↥(clusterLaws ν S p))

theorem closed : IsClosed (symmetric hν hS hp d x : Set (H d x)) :=
  (Spin.fixed_closed d x).inter (Cube.fixed_closed hν hS hp d x)

theorem separated : Separates (symmetric hν hS hp d x) (template d x) :=
  fun _ => symmetric_separated hν hS hp d x

include hb ht in
theorem family : Family (step d) (symmetric hν hS hp d) (template d) where
  heat := heat d hν hp hb ht
  finite := finite_band d hν hp hb ht
  closed := closed hν hS hp d
  invariant y := (separated hν hS hp d y).invariant (closed hν hS hp d y)
    (cyclic_symmetric hν hS hp d y)
  mem := template_mem hν hS hp d
  separates := separated hν hS hp d
  moments := template_gram hν hS hp d

include hν hS hp d hb ht in
theorem gap {L M : ℝ} (h : L < M) :
    ∃ r : ℝ, L < r ∧ r ≤ M ∧ band (step d x) L = band (step d x) r := by
  obtain ⟨_,hx⟩ := (realizes_iff hν hS hp).mp x.property
  have hc := Dose.Sphere.conformal (d x) hν hS hp hx
  have ho := Dose.Sphere.orbit (d x) hν hS hp hx
  obtain ⟨_,_,hf⟩ := Dose.Sphere.count hν hp hb ht
  obtain ⟨r,hr,hr',he⟩ := Stress.Insertion.Radial.band_gap hc ho h (hf hx (d x) M).1
  refine ⟨r,hr,hr',?_⟩
  unfold step
  rw [Dose.Sphere.band_eq hc ho (hf hx (d x) L).1,
    Dose.Sphere.band_eq hc ho (hf hx (d x) r).1,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection
end
