module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Turns
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Preparation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Return

/-! Neutral replica measurements on one radial image. The cone,
its action, the magnetic direction and both angular channels
are obtained from these readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open Stress.Insertion.Radial
open Leg (Magnetic Geometry)
open Selection.Threshold (Fiber)
open Mirror (singlet)
open Crossing (Spectrum)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ d : ℝ} {P : Fiber.{0,0}} {Ω : P.E}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {Q : FieldLaw 2} {μ : Spectrum}

open NonGaussian (betaChi)

structure Measurement (K : Kernel 2) (Δ d : ℝ) (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] where
  place : E →ₗᵢ[ℝ] Magnetic K Δ
  family : Set E
  projected : Projection family
  stable : ∀ i : Fin 3, ∀ x ∈ family, ∃ y ∈ family, place y = Leg.flip K Δ i (place x)
  index : ℕ → Type
  state : ∀ k, index k → E
  inside : ∀ k i, state k i ∈ family
  initial : ∀ i, ∃ a : ℝ, state 0 i = a • Dipole.source place
  total : ∀ x, (∀ k i, ⟪x,state k i⟫_ℝ = 0) → x = 0
  insert : ∀ k i, ∃ (q : index 0) (p : index k) (a b : ℝ) (z : E), a ≠ 0 ∧ z ∈ family ∧
    Nonempty (Replica.Insert (generated family) (state 0 q) (state k p) (state (k+1) i) z a b)
  entry : Fin 3 → ℕ → Bool → MatrixElement E
  smooth : ∀ i k b, Replica.Smooth (generated family) family (entry i k b)
  prepare : ∀ R : Turns (generated family),
    (∀ i x, place (R.move i x) = Leg.flip K Δ i (place x)) →
    ∀ i, Nonempty (Leg.Preparation K R i (Dipole.source place) Δ d (entry i))

variable [FiniteDimensional ℝ E]

theorem Measurement.spans (A : Measurement K Δ d E) : Submodule.span ℝ A.family = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← total_of_orthogonal A.state A.total]
  refine Submodule.span_mono ?_
  rintro _ ⟨k,i,rfl⟩
  exact A.inside k i

variable {ν : Collision.State} {L : LatticeFamily} {p : RealTest}
    {hL : IsRawField L} {u : ℕ → ℕ}

theorem Measurement.detect [Nontrivial E] (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
    (hb : Bond.Recovers ν hL p) (ht : Current.BoundedTwist) (h : Uniqueness.Realizes ν L p u Q)
    (r : Bond.Radial Q Δ μ) (A : Measurement r.K Δ d E) :
    Dipole.source A.place ≠ 0 ∧ (0 < d → Module.finrank ℝ E ≤ 1) := by
  have hg := Leg.geometry hν hp hb h r
  obtain ⟨R,hr⟩ := turns_of_image hg A.place A.spans A.stable
  have hs := Dipole.source_fixed hg R A.place hr
  have ha (i) := Leg.pairing hν hp hb ht h r (A.prepare R hr i).some
  let D := data A.projected R (Dipole.source A.place) hs (le_refl _) A.index A.state A.inside
    A.initial A.total A.insert A.entry (fun i => (ha i).some) A.smooth
  exact ⟨D.words.dipole_ne (D.projected.acute D.generates),D.rank⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral
end
