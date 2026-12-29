module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reduce.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reduce.Test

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

include hν hS ha hl hn hre him hB hb hu

/-- A test on one fixed three-dimensional neighborhood suffices to
delete observations whose conditional prediction gain tends to zero. -/
theorem step (n : ℕ) (B : ℕ → Set Site)
    (hg : ∀ ε : ℝ, 0 < ε → ∃ A : ℕ → Set Site,
      (∃ y : ℕ → Lp ℝ 2 ρ, (∀ i, y i ∈ view (r.mesh i) (A i)) ∧
        Tendsto y U (𝓝 (Transport.embed r.field h))) ∧
      ∀ᶠ i in U, ∀ F : SpinConfiguration 2 → ℝ, Test F 1 →
        DependsOn F (location (a i) ⁻¹' Local.neighborhood u v n) →
          (∫ σ, (ν.toMeasure[F | Cell.information (A i)] σ -
            ν.toMeasure[F | Cell.information (B i)] σ)^2 ∂ν.toMeasure) ≤ ε) :
    ∃ y : ℕ → Lp ℝ 2 ρ, (∀ i, y i ∈ view (r.mesh i) (B i)) ∧
      Tendsto y U (𝓝 (Transport.embed r.field h)) := by
  obtain ⟨F,z,hF,hd,he,hz⟩ := tests r hν hS ha hl hn hre him hB hb n
  have hf (i : ℕ) : MemLp (F i) 2 ν.toMeasure :=
    MemLp.of_bound (hF i).1.aestronglyMeasurable 1
      (.of_forall fun σ => (Real.norm_eq_abs _).trans_le ((hF i).2 σ))
  refine project r.mesh B hf he (hz.mono_left hu) ?_
  intro ε hε
  obtain ⟨A,hA,hloss⟩ := hg ε hε
  exact ⟨A,hA,hloss.mono fun i hi => hi (F i) (hF i) (hd i)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Reduce
end
