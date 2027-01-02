module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin.Chosen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Decision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Observation

/-! The signed responses on a fixed set of pins are chosen before the
direction, the pinned word, and the price used by the inverse program. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Paired

open Critical Filter MeasureTheory NonGaussian Stress Reference
open Meet.Restart.Tagged (reader)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (bits)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Letter.Packet.Field (rebase Model)
open Chain.Scale.Report.Gain.Ladder (tri width_tri)
open Chain.Scale.Cap.Physical (Stationary Layout CutWidths)
open Equator.Law (dimension)
open Network.Eliminate (low)
open Network.Flow (Spectrum Wide)
open Selection.Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Chain.Scale.Report.Gain.Joining
open Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare.Rooted (Anchored FieldFamily)
open Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
  (Quote Display Register Block outerProtection)
open scoped Classical Topology

set_option maxHeartbeats 2200000
set_option maxRecDepth 7168
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 250000
open Network
open Precision.Seed.Bare.Rooted (FieldPrint FieldChart)
open Calibration.Parent.Seed
open Chain.Scale.Cap.Physical (Modes)
open Network.Flow.Slot (Mass scale)
open Letter.Period.Magnetic.Report (Step)
open Meet.Terminal (rule)
open Precision.Seed.Bare.Rooted (Prepared Priced)
open UniqueCFT.Report (Law)
open Acceleration
open Chain.Scale.Report.Gain

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2}
    {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {hQ : Q ∈ clusterLaws ν S p} {hw : Equator.Rigid.Measured ν S p}
    [FiniteDimensional ℝ (low Q (dimension p Q) 44)]
    {E : OrthonormalBasis κ ℝ (low Q (dimension p Q) 44)}
    {q₀ : OrthonormalBasis ι ℝ (sector (Spectrum.measured hν hS hp hw hQ).system
      (Spectrum.measured hν hS hp hw hQ).orthogonal 44)}
    {L : Layout hν S p (Spectrum.measured hν hS hp hw hQ) E q₀}
    {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [Nonempty A] {k M k₀ : ℕ} {σ C₀ : ℝ}
    {ω : CutWidths L.a σ} {θ₁ : Wide} {hθ : θ₁.val ≤ 1/10}
    [FiniteDimensional ℝ (low Q (dimension p Q) 3)]

local notation "Δ₀" => dimension p Q
local notation "sp₀" => Spectrum.measured hν hS hp hw hQ
variable {x : MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A k}
    {q : Quote (Spectrum.measured hν hS hp hw hQ)}

variable {a : Paired x q M}

local notation "m₀" => tri (L.a*k)
local notation "Λ" => (A × Tag.Bits)
local notation "X₀" => a.R.supply
local notation "F₀" => a.R.supply.atWidth a.R.θ a.R.small

open Experiment (Direction)
open Shield.Frontier.Letter.Activation.Route

variable {c : Column a} {pad : A × Tag.Bits} {k₁ q₁ q₂ : ℝ}
    {u : Tariff c pad k₁ q₁ q₂}
    {s : x.Session} {t : s.Record} {z : t.Sheet} {v : Motion a z}
    {ι' : Type} [Fintype ι'] {π : (ι' → ℝ) → Modes x.v} (d : Insertion u v π)

local notation "dc" => x.s.setup.orthonormalBasis.toBasis.equivFunL.toContinuousLinearMap
local notation "Γ" => dc ∘ π
local notation "φ₀" => fun b : Modes x.v => fun j => t.b j (dc b)
local notation "V₁" => Direction φ₀ π
local notation "curve" => a.B.J.move ∘ v.f ∘ Γ
local notation "letters" => fun i : V₁ => fun τ : ℝ =>
  c.U (a.B.X.F.widen a.R.μ.val a.R.θ.val (curve (τ • i.val)))

open Network.Mobius.Table (Mesh)
open Shield.Spectator.Free (Certificate Measures)
open Shield.Spectator.Family (along_zero along_analytic)
open Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
  (MeasuredPins collected_signal)
open Translation.Reversal.Monomial (Responses SignedPins zone unassigned probes)
open Translation.Reversal.Origin (onChart)
open Shield.Zoom (signedMass)
open Equator.Rigid (normalizedLaw)
open Experiment.Reading (groupedReader)

local notation "r₂" => Subtype.val (scale a.B.X.F a.R.ℓ)
local notation "u₁" => r₂*(1/2+Live.aperture m₀ (max a.B.u x.v.a) a.R.δ)
local notation "ray" => fun i : V₁ => fun τ : ℝ => curve (τ • i.val)
local notation "mounted₀" => fun i => Band.mounted a.R.ℓ c.S.grading a.B.X.h.upper
  a.B.X.h.fit.one a.R.θ (letters i)
local notation "reader₀" => groupedReader x.v.W Δ₀ m₀

include d

theorem Insertion.private_unit : u₁ ≤ 1 :=
  ((le_add_of_nonneg_right d.private_bounds.2.1).trans d.private_bounds.2.2.1.le).trans
    (Flow.Slot.scale_le_one ..)

set_option maxHeartbeats 3800000 in
theorem Insertion.measured_pins {b : Mesh ν S p Q 1} {D H q' C : ℝ}
    (hC : Certificate hν b a.B.X D H q' C) {V X : Finset Site} (hM : V ⊆ X) :
    ∃ B : Responses a.B.X.F u₁ r₂ X V (Word Λ m₀),
      SignedPins (reader₀).sensor (normalizedLaw Q) C B ∧
      (∀ J w, ∃ f, Measures hν b a.B.X D H q'
        (zone m₀ (max a.B.u x.v.a) (unassigned V J)) a.R.ℓ w.val f ∧
        ∀ y, B J w y = a.B.X.m.a ^ Flow.count w.val.2 *
          signedMass (reader₀).sensor (normalizedLaw Q) (unassigned V J) f y) ∧
      ∀ (i : V₁) (p₀ : ↥V → Word Λ m₀) {β : Wide},
        a.R.μ.val ≤ β.val → β.val ≤ a.R.θ.val →
          MeasuredPins β a.R.θ p₀ B (fun j => mounted₀ i (p₀ j) j.val 0)
            (onChart a.B.X.valid.fit.one d.private_unit r₂ X a.R.μ β a.B.X.o (ray i) 0) := by
  obtain ⟨B,hB,he⟩ := probes hC x.v.actual.inside V X a.R.ℓ m₀ u₁
  refine ⟨B,hB,he,fun i p₀ β ha hβ => ?_⟩
  have hc := hC.atWidth (a.R.less.le.trans a.R.small)
  have hr := (v.pin_acts c).atWidth (a.R.less.le.trans a.R.small)
  exact collected_signal (X := a.R.supply) (a := x.v.a) hc he a.B.ends hr
    c.S.grading (d.letters_zero i) d.narrow p₀ hM d.private_bounds.1 d.private_unit
    ha hβ (along_zero d.initial i.val) (along_analytic d.regular i.val)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Paired
end
