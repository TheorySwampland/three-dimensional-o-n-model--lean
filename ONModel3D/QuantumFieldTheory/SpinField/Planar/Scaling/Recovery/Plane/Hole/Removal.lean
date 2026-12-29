module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Localization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Layer.Compression
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Layer.Support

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

variable {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (I : H →ₗᵢ[ℂ] (Light.Plane.clock hν t).regular V)
    (J : space μ →ₗᵢ[ℂ] H)
    (hJ : ∀ x, I (J x) = magnetic r hν hS ha hl hn hu hv ht he x)
    (L : H →L[ℂ] H)
    (hL : IsSelfAdjoint L)
    (h₁ : L (J (vacuum μ)) = J (realVector h hh))
    (h₂' : L (J (realVector h hh)) = J (realVector h₂ hh₂))
    (hm : Layer.multiplies Y Z (Light.Plane.clock hν t) V)
    (hc : ∀ j, ∃ B : H →L[ℂ] H, Commute L B ∧
      ∀ x, (Light.Plane.clock hν t).compress V (Layer.localOp Y Z j) (I x) = I (B x))

include hb hsq hs hr hd hg hX hJ hL h₁ h₂' hm hc in
/-- Removing the finite family of hole interiors. The physical inputs
are the thin operator identities, locality of its single compressions
and equal-time multiplication on the regular subspace. -/
theorem remove :
    ∃ y : ℕ → Lp ℝ 2 ρ,
      (∀ i, y i ∈ lpMeas ℝ ℝ ((Cell.information (X i)).comap (π i)) 2 ρ) ∧
      Tendsto y U (𝓝 (Transport.embed r.field h)) := by
  have eq := Layer.identity Y Z (Light.Plane.clock hν t) V I L hm hc univ hL
    (J (vacuum μ)) (J (realVector h hh)) (J (realVector h₂ hh₂)) h₁ h₂'
  rw [hJ,hJ,hJ,Embedding.magnetic_vacuum] at eq
  exact localization r hν hS ha hl hn hu hv hh hh₂ hb hsq Y Z X hX hs hr hd hg eq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole
end
