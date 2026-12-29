module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Represent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Layer.Predict
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Extract

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole

open Critical Scaling Filter MeasureTheory Strong
open NonGaussian (betaChi)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord)
open Scaling.Equator.Loop.Time
open Recovery.Plane.Embedding (lattice realVector physical magnetic)
open scoped Topology ComplexInnerProductSpace

variable {Ξ : Type*} [MeasurableSpace Ξ]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Light.Index} (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    {h h₂ : Lp ℝ 2 μ.toMeasure} (hh : h ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure)
    (hh₂ : h₂ ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure)
    (hb : ∀ᵐ ω ∂μ.toMeasure, |h ω| ≤ 1) (hsq : ⇑h₂ =ᵐ[μ.toMeasure] fun ω => (h ω)^2)

open StatisticalMechanics Finset
open Scaling.Equator.Plane (place)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    (Y Z : ι → Layer.Region) (X : ℕ → Set Site)
    (hX : ∀ i j, j ∉ Layer.holes Y univ i → place j ∈ X i)
    {b : ℕ → ℝ} {K s : ℝ} (hs : 0 < s) (hr : Tendsto b (U : Filter ℕ) atTop)
    (hd : ∀ᶠ i in U, Layer.separated Y Z i)
    (hg : ∀ᶠ i in U, Layer.room Y Z b K s i)

include hb hsq hs hr hd hg hX in
/-- Equality of the two matrix elements for the actual resampling
matrices recovers the magnetic variable on the exterior spin record. -/
theorem localization
    (he : let j := physical r hν hS ha hl hn hu hv
          let T := Light.Ultra.operator V (Layer.joint Y Z univ)
          ⟪j (realVector h hh),T (j (realVector h hh))⟫ =
            ⟪j (realVector h₂ hh₂),T (Light.Ultra.vector V Light.Wave.state)⟫) :
    ∃ y : ℕ → Lp ℝ 2 ρ,
      (∀ i, y i ∈ lpMeas ℝ ℝ ((Cell.information (X i)).comap (π i)) 2 ρ) ∧
      Tendsto y U (𝓝 (Transport.embed r.field h)) := by
  obtain ⟨f,hf,hf₂,hlim⟩ := represent r hν hS ha hl hn hu hv hh hh₂ hb hsq
  dsimp only at he
  rw [hf,hf₂] at he
  exact Extract.localization hν hu hv _ f π r.mesh (Layer.holes Y univ) X hX
    (hlim.mono_left hu) (Layer.predict Y Z hv hd hs hr hg f he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole
end
