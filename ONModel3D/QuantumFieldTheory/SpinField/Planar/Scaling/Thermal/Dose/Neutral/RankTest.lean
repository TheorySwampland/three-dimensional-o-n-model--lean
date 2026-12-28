module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Measurement

/-! A first-band test on the canonical kernel of a single
cluster. The lower endpoint follows from the actual projected
dipole, and the angular and replica tests give multiplicity one. -/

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
open Equator.Rigid (normalizedKernel)

def Tested (P : Fiber.{0,0}) (Ω : P.E) (Q : FieldLaw 2) (Δ e : ℝ) : Prop :=
  P.heat Ω = Ω ∧ (∀ y ∈ P.invariant, P.heat y ∈ P.invariant) ∧
    ∀ d ≤ e, First P Ω d →
      ∃ A : Measurement (normalizedKernel Q) Δ d (singlet P Ω d), Heat A.place A.family

variable {ν : Collision.State} {L : LatticeFamily} {p : RealTest}
    {hL : IsRawField L} {u : ℕ → ℕ} {e : ℝ}

theorem Tested.rank (ha : Tested P Ω Q Δ e) (hν : IsFreeBoundaryState betaChi ν)
    (hp : p ≠ 0) (hb : Bond.Recovers ν hL p) (ht : Current.BoundedTwist)
    (h : Uniqueness.Realizes ν L p u Q) (hd : Bond.Detected Q Δ e) :
    Module.finrank ℝ (singlet P Ω e) ≤ 1 := by
  by_cases h₀ : singlet P Ω e = ⊥
  · by_contra! hn
    exact Submodule.nontrivial_iff_ne_bot.mp
      (Module.nontrivial_of_finrank_pos (zero_lt_one.trans hn)) h₀
  obtain ⟨d,hde,hf⟩ := first h₀
  have hr : ∃ (μ : Spectrum) (r : Bond.Radial Q Δ μ), r.K = normalizedKernel Q := by
    obtain ⟨_,μ,⟨r⟩,_⟩ := hd
    exact ⟨μ,Bond.Stationary.canonical r hν hL hp h.cluster⟩
  obtain ⟨μ,r,hr⟩ := hr
  have hx : ∃ A : Measurement r.K Δ d (singlet P Ω d), Heat A.place A.family := by
    rw [hr]
    exact ha.2.2 d hde hf
  obtain ⟨A,hm⟩ := hx
  let _ : Nontrivial (singlet P Ω d) := Submodule.nontrivial_iff_ne_bot.mpr hf.1
  have he := hf.eigen ha.1 ha.2.1 (Leg.geometry hν hp hb h r) A.spans hm
  obtain ⟨hs,hm'⟩ := A.detect hν hp hb ht h r
  have hle := Dipole.floor hν hp hb h hd r A.place he hs
  obtain ⟨hl,_,he',_⟩ := hd.interval hν hL h.limit
  rw [le_antisymm hle hde]
  exact hm' (by linarith only [hl,he',hle])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral
end
