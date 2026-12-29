module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Measured.Space
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Model

/-! The symmetric magnetic preparation family before a thermal
direction is chosen. Each law may use its own radial expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Measured

open Critical MeasureTheory Filter Set
open NonGaussian (betaChi)
open Thermal
open Selection.Threshold Selection.Threshold.Transport
open Stress Stress.Insertion.Radial
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Δ : ↥(clusterLaws ν S p) → ℝ} {σ : ↥(clusterLaws ν S p) → Crossing.Spectrum}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (d : ∀ x : ↥(clusterLaws ν S p), Bond.Radial x.val (Δ x) (σ x))
    (x : ↥(clusterLaws ν S p))

include hν hS hp d

theorem heat : Cut.Heat (step d x) := by
  obtain ⟨_,h⟩ := (realizes_iff hν hS hp).mp x.property
  have hc := Dose.Sphere.conformal (d x) hν hS hp h
  have ho := Dose.Sphere.orbit (d x) hν hS hp h
  refine Cut.Heat.of_compact (flow_symm hc ho unit_time)
    ((step d x).opNorm_le_bound zero_le_one fun v => ?_)
    (compact hν hS hp x.property (d x) unit_time.1 (Real.exp_lt_one_iff.mpr (by norm_num)))
  rw [one_mul]
  exact flow_contract hc ho unit_time v

theorem finite_band (L : ℝ) : FiniteDimensional ℝ (band (step d x) L) := by
  obtain ⟨_,h⟩ := (realizes_iff hν hS hp).mp x.property
  have hf := finite hν hS hp x.property (d x) L
  unfold step
  rw [Dose.Sphere.band_eq (Dose.Sphere.conformal (d x) hν hS hp h)
    (Dose.Sphere.orbit (d x) hν hS hp h) hf]
  exact hf

theorem gap {L M : ℝ} (h : L < M) :
    ∃ r : ℝ, L < r ∧ r ≤ M ∧ band (step d x) L = band (step d x) r := by
  obtain ⟨_,hx⟩ := (realizes_iff hν hS hp).mp x.property
  have hc := Dose.Sphere.conformal (d x) hν hS hp hx
  have ho := Dose.Sphere.orbit (d x) hν hS hp hx
  have hf := finite hν hS hp x.property (d x)
  obtain ⟨r,hr,hr',he⟩ := band_gap hc ho h (hf M)
  refine ⟨r,hr,hr',?_⟩
  unfold step
  rw [Dose.Sphere.band_eq hc ho (hf L),Dose.Sphere.band_eq hc ho (hf r),he]

theorem family : Projection.Family (step d) (symmetric hν hS hp d) (template d) where
  heat := heat hν hS hp d
  finite := finite_band hν hS hp d
  closed := Projection.closed hν hS hp d
  invariant y := (Projection.separated hν hS hp d y).invariant
    (Projection.closed hν hS hp d y) (cyclic_symmetric hν hS hp d y)
  mem := template_mem hν hS hp d
  separates := Projection.separated hν hS hp d
  moments := template_gram hν hS hp d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Measured
end
