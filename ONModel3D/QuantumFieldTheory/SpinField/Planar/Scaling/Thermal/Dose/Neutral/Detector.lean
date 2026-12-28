module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Reading

/-! The neutral detector uses only the one-step and two-step
magnetic comparison and the projected replica tables. It needs
no singlet normalization, energy equality or angular assumption. -/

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

def Projected (P : Fiber.{0,0}) (Ω : P.E) (Q : FieldLaw 2) (Δ e : ℝ) : Prop :=
  P.heat Ω = Ω ∧ (∀ y ∈ P.invariant, P.heat y ∈ P.invariant) ∧
    ∀ d ≤ e, First P Ω d →
      ∃ A : Reading (normalizedKernel Q) Δ d (singlet P Ω d), Heat A.place A.family

variable {ν : Collision.State} {B : LatticeFamily} {p : RealTest}
    {hB : IsRawField B} {u : ℕ → ℕ} {e : ℝ}

theorem Projected.rank (ha : Projected P Ω Q Δ e) (hν : IsFreeBoundaryState betaChi ν)
    (hp : p ≠ 0) (hb : Bond.Recovers ν hB p) (ht : Current.BoundedTwist)
    (h : Uniqueness.Realizes ν B p u Q) (hd : Bond.Detected Q Δ e) :
    Module.finrank ℝ (singlet P Ω e) ≤ 1 := by
  by_cases h₀ : singlet P Ω e = ⊥
  · by_contra! hn
    exact Submodule.nontrivial_iff_ne_bot.mp
      (Module.nontrivial_of_finrank_pos (zero_lt_one.trans hn)) h₀
  obtain ⟨d,hde,hf⟩ := first h₀
  obtain ⟨hl,_,he',_⟩ := hd.interval hν hB h.limit
  obtain ⟨L,μ,⟨r₀⟩,hL,hμ,_⟩ := id hd
  obtain ⟨r,hr⟩ := Bond.Stationary.canonical r₀ hν hB hp h.cluster
  have hx : ∃ A : Reading r.K Δ d (singlet P Ω d), Heat A.place A.family := by
    rw [hr]
    exact ha.2.2 d hde hf
  obtain ⟨A,hm⟩ := hx
  let _ : Nontrivial (singlet P Ω d) := Submodule.nontrivial_iff_ne_bot.mpr hf.1
  have he := hf.eigen ha.1 ha.2.1 (Leg.geometry hν hp hb h r) A.spans hm
  have hle := Dipole.floor hν hp hb h hd r A.place he A.visible
  rw [le_antisymm hle hde]
  exact A.simple hν hp hb ht h r hL hμ he (by linarith only [hl,he',hle]) hde

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral
end
