module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Sampling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Contact

/-! Pulse words can now be built on an individual cluster law.
There is no need to choose another realization or extract another
positive-length profile for each required pair of words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Window.Pulse

open Critical NonGaussian
open Window.Pulse.Tube (Box)
open Window.Pulse.Tube.Box (Bound)
open UniqueCFT.Entropy.PulseWord UniqueCFT.Entropy.PulseWord.Path
open scoped ENNReal

universe u

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {F : Finset Sweep.Site → ℝ} {Λ : ℕ → Finset Sweep.Site}
    {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {C d : ℝ} {Q : FieldLaw 2 → ℝ → ℝ → ℝ → ℝ → Prop}
    {Z : FieldLaw 2 → ℝ → ℝ} {ρ : FieldLaw 2 → ℝ}
    {A H E : ℝ} {f : ℝ → FieldLaw 2 → ℝ}

def CutTest (Q : FieldLaw 2 → ℝ → ℝ → ℝ → ℝ → Prop) (ρ : FieldLaw 2 → ℝ)
    (f : ℝ → FieldLaw 2 → ℝ) (A H E : ℝ) (P : FieldLaw 2) : Prop :=
  ∀ h : ℝ, ∀ hh : 0 < h, h < H → ∀ ε : ℝ, ∀ hε : 0 < ε, ε < E → ∀ he : ε < 1 / 4,
  ∃ (G : ℝ → ℝ) (b : Rail.Ledger G) (α : Type u) (c : Cut α ℝ≥0∞)
    (r : Path → Path → ℝ≥0∞), (∀ l : ℤ, G (2 * 2 ^ l) ≤ A) ∧
    Line.Detector (Q P 2) b (ρ P) ∧ c.Realizes r ∧ c.Chain ∧ (∀ p v, r p v ≠ ⊤) ∧
    Table.Compare f P r h ∧
    LocalSteps (net (fun p v => (r p v).toReal) (b.correction (Rail.speed hh hε he)))

theorem Table.lattice (hf : Table ν S p F f)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (h : Box F Λ R) (ht : TranslationInvariant F) (hC : 0 ≤ C)
    (hd : 0 < d) (ha : ∀ᵐ ω ∂Sweep.law, Bound Λ R ω C d) (hA : 0 ≤ A)
    (hq : ∀ P ∈ clusterLaws ν S p, Tube.Magnetic (Q P) (Z P) (ρ P))
    (hr : Rectangle ν S p F Q Z)
    (hc : ∀ P ∈ clusterLaws ν S p, CutTest.{u} Q ρ f A H E P) :
    Lattice (fun v s => Tube.arm F v s / v) (Tube.reading F) (C / 2 + 1)
      (5 / 2 * (32 * 1536 * A)) (min H 1) (min E (1 / 4)) := by
  apply Box.probe_lattice.{u} hν hS hp h ht hC hd ha hA hq
  intro P hP a hv hy
  obtain ⟨hl,hu⟩ := hr P hP a hv hy
  refine ⟨hl,hu,?_⟩
  intro q _ s hs hs' ε hε hε' he
  obtain ⟨G,b,α,c,r,hg,hb,hreal,hchain,hfin,hcomp,hstep⟩ := hc P hP s hs hs' ε hε hε' he
  refine ⟨G,b,α,c,r,hg,hb,hreal,hchain,hfin,?_,hstep⟩
  have hy' : Tendsto (probe ν S p ∘ (fun j => -log (a j).val)) atTop (𝓝 P) := by
    simpa only [probe,Function.comp_def,Selection.Speed.spacing_neg_log] using hy.1
  exact (hf.contact_iff (h.entropy ht) (Selection.Speed.tendsto_neg_log hv) hy' hs r).mpr hcomp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm
end
