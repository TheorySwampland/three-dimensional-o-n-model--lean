module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Dense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Reports
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Recovery
import Mathlib.Tactic.Positivity

/-! Simultaneous realization of all the bounded magnetic readings
and all the bounded wall reports in a single finite radial band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving

open Filter
open scoped Topology InnerProductSpace

open Critical Critical.Interaction MeasureTheory QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress (magneticExtension)
open Stress.Insertion.Radial (flow)
open Stress.Multiple.Expansion.Window (width)
open Planar.Recovery.Layer.Match.Sphere (rev)

variable {S : LatticeFamily} {b : ℕ → Length.Band} {a z : ℕ → Spacing} {Δ : ℝ}
  {L : ℕ → Infrared.Row} {G : ℝ → ℝ} {H : Dipole} {r u w : ℕ → ℝ}
  {Y : FieldLaw 2} {K : Kernel 2} {μ : FieldLaw 2}

open Correlation (tick)
open Dose.Leg (Magnetic)
open Dose.Neutral.Dipole (vacuum)
variable {p C M H₀ : ℝ} {n : ℕ}

/-- All the bounded observations use one subsequence and one inverse orbit.
The fixed family at each radius still approximates its own exterior sign. -/
theorem orbit (hS : IsRawField S) (h : Reheat.Realization S b a z Y)
    (hs : Scales Y Δ) (g : Chart (unitLaw Y) K Δ) (ha : Aligned L b a u)
    (hm : Menu S b a z Δ) (ht : Expansion.Trial L G H r u w Δ p C M H₀ n)
    (hp : 0 < p) (hgap : p < 4*Δ)
    (hb : ∀ J, FiniteDimensional ℝ (Stress.Insertion.Radial.Band (magneticExtension K) Δ J)) :
    ∃ (φ : ℕ → ℕ) (v : ℕ → Magnetic K Δ) (J : ℝ), StrictMono φ ∧
      Expansion.Represents g.image (form hS Δ a z L G H r w) φ v ∧
      Wedge.Inverse (magneticExtension K) Δ J p (v 0) tick v ∧
      (∀ j, ⟪v j,vacuum K Δ⟫_ℝ = 0) ∧
      ∀ j : ℕ, ∀ (δ : ℝ) (hδ : 0 < δ),
        Infrared.Record (Row.state ∘ (L ∘ φ)) (layer (L ∘ φ) G H (r ∘ φ) (u ∘ φ) (w ∘ φ) j 1)
          (fun i => score (layer (L ∘ φ) G H (r ∘ φ) (u ∘ φ) (w ∘ φ) j 64 i) hδ) (v 0) := by
  have he := recover hS h hs g ha hm ht
  obtain ⟨d,hd,hrate⟩ := Expansion.slope hp hgap
  let J : ℝ := p + d*p + 1
  obtain ⟨φ,v,hφ,hr,hv⟩ := Expansion.orbit g.conformal g.bounded (g.separates J)
    (nested hS g) (hb J) (p := p) (Expansion.bounded ht he)
    (Expansion.high ht he g.conformal g.bounded hd hrate
      (show 0 ≤ J by unfold J; positivity) (lt_add_one _))
  exact ⟨φ,v,J,hφ,hr,hv,centered hS g hr,
    (reports hS ha hm ht).record g.conformal g.bounded hv hφ hr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving
end
