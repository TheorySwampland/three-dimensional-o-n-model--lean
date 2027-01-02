module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Decision
import Mathlib.Tactic.Choose

/-! Choose the continuation radius only after the finite marked set is fixed. The motion bounds and the kernel price are independent of that choice. -/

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

set_option maxHeartbeats 3800000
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

open scoped NNReal
open Translation.Reversal.Monomial (probe_room inside_le)

local notation "r₂" => Subtype.val (scale a.B.X.F a.R.ℓ)
local notation "N₀" => a.strongTuning
local notation "u₁" => r₂*(1/2+Live.aperture m₀ (max a.B.u x.v.a) a.R.δ)
local notation "v₁" => r₂*Precision.Chart.Child.inside m₀ a.B.u
local notation "v₂" => r₂*Precision.Chart.Child.inside m₀ (max a.B.u x.v.a)
local notation "mounted₀" => fun i => Band.mounted a.R.ℓ c.S.grading a.B.X.h.upper
  a.B.X.h.fit.one a.R.θ (letters i)


structure AssignmentFor (I Z : Type) (cost : ℝ → ℝ → ℝ)
    (path : ℝ → ℝ → I → Z → Site → Type)
    (ready : ∀ P Q₁, (∀ i p j, path P Q₁ i p j) → I → Finset Site → ℝ≥0 → Prop) where
  P : ℝ
  Q₁ : ℝ
  first : 1 ≤ P
  second : 1 ≤ Q₁
  rate : 1 ≤ cost P Q₁
  motion : ∀ i p j, path P Q₁ i p j
  radius : I → Finset Site → ℝ≥0
  positive : ∀ i V, 0 < radius i V
  room : ∀ i V, ready P Q₁ motion i V (radius i V)

theorem AssignmentFor.pack {I Z : Type} {cost : ℝ → ℝ → ℝ}
    {path : ℝ → ℝ → I → Z → Site → Type}
    {ready : ∀ P Q₁, (∀ i p j, path P Q₁ i p j) → I → Finset Site → ℝ≥0 → Prop}
    (h : ∃ P ≥ (1:ℝ), ∃ Q₁ ≥ (1:ℝ), 1 ≤ cost P Q₁ ∧
      ∃ gU : ∀ i p j, path P Q₁ i p j, ∀ i V, ∃ ρ > (0:ℝ≥0), ready P Q₁ gU i V ρ) :
    Nonempty (AssignmentFor I Z cost path ready) := by
  obtain ⟨P,hP,Q₁,hQ,hr,gU,h⟩ := h
  choose ρ hp hρ using h
  exact ⟨⟨P,Q₁,hP,hQ,hr,gU,ρ,hp,hρ⟩⟩

abbrev Assignment {θ : Wide} (h₀ : a.R.μ.val < θ.val) (hχ : θ.val < a.R.θ.val) :=
  AssignmentFor (V₁) (Word Λ m₀)
    (Band.rate a.B.X.F N₀ d.B₂ r₂ u₁ v₁ x.s.rank d.C₁ d.M₁ θ a.R.θ)
    (fun P Q₁ i p j => Band.Motion P Q₁ (mounted₀ i p j))
    (fun _ _ gU i V ρ =>
      let _ := a.B.t.nonempty
      ∀ (p : Word Λ m₀) (j : ↥V),
        (Band.stepGerm (d.privateSeam i) d.room d.privateSetup d.privateSize h₀ hχ
          d.private_bounds.1 d.private_bounds.2.1 d.private_bounds.2.2.1 (gU i p j.val)).Room ρ)

theorem Insertion.assign {θ : Wide} (h₀ : a.R.μ.val < θ.val) (hχ : θ.val < a.R.θ.val) :
    Nonempty (Assignment d h₀ hχ) := by
  let _ := a.B.t.nonempty
  apply AssignmentFor.pack
  exact d.decision h₀ hχ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Paired
end
