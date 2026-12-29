module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reduce.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reduce.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Remote

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Reduce

open Critical Scaling Filter MeasureTheory Strong
open NonGaussian (betaChi)
open Footprint (planeLift)
open Stress.Fixed.Gap.Report (Test)
open Strong.Magnetic (info)
open UniqueCFT.Entropy.Kosaki (lpMeas_mono)
open StatisticalMechanics
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))

    {u v : ℂ} (hre : u.re ≤ v.re) (him : u.im ≤ v.im)
    {h : Lp ℝ 2 μ.toMeasure}
    (hB : h ∈ lpMeas ℝ ℝ (Separation.Boundary.germ (planeLift '' Local.rectangle u v))
      2 μ.toMeasure) (hb : ∀ᵐ ω ∂μ.toMeasure, |h ω| ≤ 1)


    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {δ : ℝ}

include hν hS ha hl hn hre him hB hb hu

/-- Remove the remaining unbounded exterior record. The radius is
chosen after fixing a physical neighborhood for the local test. -/
theorem far
    (hs : ∀ᶠ M : ℝ in atTop,
      ∃ y : ℕ → Lp ℝ 2 ρ,
        (∀ i, y i ∈ view (r.mesh i) (Seam.Geometry.base (a i) u v δ M)) ∧
        Tendsto y U (𝓝 (Transport.embed r.field h))) :
    ∃ y : ℕ → Lp ℝ 2 ρ,
      (∀ i, y i ∈ view (r.mesh i) (center (a i) u v δ)) ∧
      Tendsto y U (𝓝 (Transport.embed r.field h)) := by
  obtain ⟨N,hN,hbox⟩ := window_bound ha u v 0
  refine step r hν hS ha hl hn hre him hB hb hu 0 _ ?_
  intro ε hε
  obtain ⟨m,_,hgap⟩ := Remote.eventually_prediction hν hN hε
  obtain ⟨M,hM,hA⟩ := ((eventually_ge_atTop ((m:ℝ)+1)).and hs).exists
  refine ⟨fun i => Seam.Geometry.base (a i) u v δ M,hA,?_⟩
  filter_upwards [hbox.filter_mono hu,((radius_tendsto ha).eventually hgap).filter_mono hu]
    with i hi hεi F hF hd
  have hdep : DependsOn F ((finite_window (a i) u v 0).toFinset : Set Site) := by
    simpa only [Set.Finite.coe_toFinset] using hd
  have hgap' := hεi 0 _ _ _ (flat_center (a i) u v δ) hi
    (exterior_disjoint (a i) m hM) F hF hdep
  rw [Set.Finite.coe_toFinset] at hgap'
  rw [base_eq]
  exact hgap'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Reduce
end
