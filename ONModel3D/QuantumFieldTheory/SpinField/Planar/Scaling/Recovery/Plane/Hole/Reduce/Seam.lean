module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reduce.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reduce.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Seam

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
    {δ : ℝ} (hδ : 0 < δ)

include hν hS ha hl hn hre him hB hb hu hδ

/-- Delete the two thin horizontal seams on the original coupling,
holding the outer frame fixed. -/
theorem seams {M : ℝ} (hM : 0 ≤ M) (hbot : -(M-1) < u.im-δ) (htop : v.im+δ < M-1)
    (hs : ∀ᶠ w : ℝ in 𝓝[>] 0,
      ∃ y : ℕ → Lp ℝ 2 ρ,
        (∀ i, y i ∈ view (r.mesh i) (Seam.lattice a u v δ M w i)) ∧
        Tendsto y U (𝓝 (Transport.embed r.field h))) :
    ∃ y : ℕ → Lp ℝ 2 ρ,
      (∀ i, y i ∈ view (r.mesh i) (Seam.Geometry.base (a i) u v δ M)) ∧
      Tendsto y U (𝓝 (Transport.embed r.field h)) := by
  obtain ⟨n,hn'⟩ := (Local.width_tendsto.eventually_le_const (half_pos hδ)).exists
  refine step r hν hS ha hl hn hre him hB hb hu n _ ?_
  intro ε hε
  obtain ⟨w,hw,hgap⟩ :=
    (hs.and (Recovery.Plane.Seam.remove hν ha him hδ hM hbot htop hε)).exists
  refine ⟨Seam.lattice a u v δ M w,hw,?_⟩
  filter_upwards [hgap.filter_mono hu] with i hi F hF hd
  apply hi (finite_window (a i) u v n).toFinset F hF
  · simpa only [Set.Finite.coe_toFinset] using hd
  · exact fun x hx => window_band hn' (by simpa only [Set.Finite.mem_toFinset] using hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Reduce
end
