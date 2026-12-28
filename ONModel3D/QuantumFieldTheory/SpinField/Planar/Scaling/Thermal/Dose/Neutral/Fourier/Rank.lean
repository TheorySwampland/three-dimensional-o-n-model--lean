module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Fourier.Source

/-! First-singlet simplicity from the canonical cosine probes.
Both heat comparisons are tested on their actual projections.
Only the two-leg vacuum factor occurs in the induction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Fourier

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open Stress.Insertion.Radial
open Stress.Geometry
open Leg (Magnetic Geometry)
open Uniqueness.Rank.Radial hiding step
open Crossing (Spectrum)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ d : ℝ} {m k : ℕ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : FieldLaw 2} {μ : Spectrum}

open NonGaussian (betaChi)
open Equator.Rigid (normalizedKernel)
open Selection.Threshold (Fiber)
open Mirror (singlet)

variable {ν : Collision.State} {B : LatticeFamily} {p : RealTest}
    {hB : IsRawField B} {u : ℕ → ℕ} {e : ℝ} {L : Bond.Line Q}
    {P : Fiber.{0,0}} {Ω : P.E}

theorem Source.simple [FiniteDimensional ℝ E] (hν : IsFreeBoundaryState betaChi ν)
    (hp : p ≠ 0) (hb : Bond.Recovers ν hB p) (ht : Current.BoundedTwist)
    (h : Uniqueness.Realizes ν B p u Q) (r : Bond.Radial Q Δ μ)
    (hd : L.Dimension e) (hu : L.Dominates μ)
    (A : Source r.K Δ d E) (he : ∀ x, Eigen (magneticExtension r.K) Δ d (A.place x))
    (h₀ : 0 < d) (hl : d ≤ e) : Module.finrank ℝ E ≤ 1 := by
  let _ := FiniteDimensional.completeSpace ℝ E
  have hg := Leg.geometry hν hp hb h r
  have hw := Bond.cluster_wick hν hB hp h.cluster
  obtain ⟨R,hr⟩ := turns_of_image hg A.place A.spans A.stable
  have hs := Dipole.source_fixed hg R A.place hr
  obtain ⟨H⟩ := Leg.Insert.axis hν hp hb ht h r hd hu A.place A.spin he h₀ hl R hr A.smooth
  exact R.rank A.acute hs (fun _ => A.visible r hg hw hd hu he hl)
    (fun i _ _ => H.separate (generates A.family) h₀ i)

def Reads (P : Fiber.{0,0}) (Ω : P.E) (Q : FieldLaw 2) (Δ e : ℝ) : Prop :=
  P.heat Ω = Ω ∧ (∀ y ∈ P.invariant, P.heat y ∈ P.invariant) ∧
    ∀ d ≤ e, First P Ω d →
      ∃ A : Source (normalizedKernel Q) Δ d (singlet P Ω d), Heat A.place (points A.place)

theorem Reads.rank (ha : Reads P Ω Q Δ e) (hν : IsFreeBoundaryState betaChi ν)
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
  have hx : ∃ A : Source r.K Δ d (singlet P Ω d), Heat A.place (points A.place) := by
    rw [hr]
    exact ha.2.2 d hde hf
  obtain ⟨A,hm⟩ := hx
  let _ : Nontrivial (singlet P Ω d) := Submodule.nontrivial_iff_ne_bot.mpr hf.1
  have hg := Leg.geometry hν hp hb h r
  have he := hf.eigen ha.1 ha.2.1 hg A.total hm
  have hw := Bond.cluster_wick hν hB hp h.cluster
  have hle := Dipole.floor hν hp hb h hd r A.place he (A.nonzero r hg hw hL hμ he hde)
  rw [le_antisymm hle hde]
  exact A.simple hν hp hb ht h r hL hμ he (by linarith only [hl,he',hle]) hde

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Fourier
end
