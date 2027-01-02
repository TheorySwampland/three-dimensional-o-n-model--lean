module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Timed.Certified
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Correction.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Correction.Actual

/-! Return the actual terms of a fixed certified scene at every admissible arm length and coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era

open Critical Filter MeasureTheory NonGaussian Reference WordJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Layer.Band.Tree (combine)
open Network.Eliminate (low)
open Network.Flow.Mark (Book)
open TreeJet (Baseline late table)
open Relay.Clock (Fund Budget)
open Relay.Layout (Context Readout)
open Relay.Relative (Certificate)
open Relay.Record (Row signal)
open Relay.Epoch.Physical (Sample)
open Lag.Axis (scale field)
open Real (exp)
open scoped Classical Topology

set_option maxRecDepth 6144
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000

variable {A X κ : Type} [Fintype A] [Fintype κ] [DecidableEq κ] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N j B n L L₀ n₀ D d l k P s t₀ : ℕ} {R ρ : Spacing}
    {Λ : FieldLaw 2} {w : ℝ} {b : Book κ} [FiniteDimensional ℝ (low Λ b.base w)]
    {θ η A₀ C b₀ ε G Z D₀ σ β H A₂ τ ξ τ₀ : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {F : Flow.Frame κ} {a : Fund ν b D₀ A₀ C b₀ B} {t : Budget a.u k l 2 σ}

variable {K : Channel (width m) A} {U : ℤ → Expansion ℕ A X}

variable {h : Context K N j B n 0 R ρ F b ε (scale F (0+n*F.long) j)}
    {α : Sensor A 0 L} {e : OrthonormalBasis κ ℝ (low Λ b.base w)}
    {hU : Baseline U s (-(j:ℤ))} {lab : Fin 2 → A → ℝ}
    {V : ∀ (_ : ℕ) (j : ℕ), X → X → Word A (j^2) → Direction} {x : X}
    {q₁ q₀ : Letters A} {hj : 1 ≤ j}
    (r : Certified a t hν h α e hU lab V x d D n₀ P θ Z G β H A₂ τ q₁ q₀ hj)

local notation "Q₀" => table hU (Relay.Layout.domain m j) x
local notation "L₁" => Reconcile.Endpoint.length F + Reconcile.Endpoint.length F

open Selection.Path Selection.Path.Series Reconcile

variable {ι : Type} [Fintype ι] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {N₁ : Network.Flow.Tuning κ} {r₁ : ℕ} {o : F.Tables} {V₁ : Network.Flow.Family → ℝ}
    {B₁ : F.Solvable ι N₁ r₁ o V₁} {u : Network.Flow.Wide}
    {M b₁ E : ℕ} {w₁ : ℕ → ℝ}
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R₁ : Family ℕ X (Meet.Resolvent.Sequence (X × (Y →L[ℝ] ℝ)))}
    {p₁ : Family ℕ X (Table.Map F.Tone)}

local notation "θ₁" => Lag.Clock.sample R₁ p₁ s k

theorem Certified.timed
    (he : F.ends = b.ends) (hp : F.Paid N₁ F.bound)
    (hσ : σ ∈ Set.Ioo (0:ℝ) 1) (hH : 1 ≤ H) (hl : (L₁) ≤ j)
    (hb : Bundle.Permits (L₁) j H 1 A₂)
    (hn : 2*Meet.depth w₁ b₁ s ≤ n) (hx : ‖x‖ ≤ 1)
    (hu : Correction.Prepared B₁ u w₁ b₁ s k M E θ₁)
    (hr : Timed.Reading h Q₀ r.f₁ lab U s x k →
      ∀ l < 2*Meet.depth w₁ b₁ s, ∀ m, m = 0 ∨ m = l+1 → ∀ y z, ∀ q ≤ k,
        |PowerSeries.coeff q (Ladder.raw h Q₀ r.f₁ r.g₁ (n-(l+1)) m y z) -
          PowerSeries.coeff q (Projection.words o u l θ₁ x (F.bridge y z m))| ≤ w₁ s^E) :
    Delay.Timed B₁ u R₁ p₁ w₁ b₁ s k M x (h.system Q₀ r.f₁ r.g₁) B n := by
  obtain ⟨K₁,hK,H₁,h₁,hw,h₂,h₃,h₄⟩ := hu
  exact Correction.actual r.measured he hn hp hK h₁ hw h₂ h₃ (h₄ x hx)
    (hr (r.reading hσ hH hl hb))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era
end
