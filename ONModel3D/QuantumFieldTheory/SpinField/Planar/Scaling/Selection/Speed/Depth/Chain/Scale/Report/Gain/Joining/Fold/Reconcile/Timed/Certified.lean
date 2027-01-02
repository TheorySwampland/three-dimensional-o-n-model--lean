module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Timed.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Era.Certified

/-! Use the fine calibration and the outer stable law from the very same certified scene. -/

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

omit [Nonempty A] in
theorem Certified.reading (hσ : σ ∈ Set.Ioo (0:ℝ) 1) (hH : 1 ≤ H)
    (hl : (L₁) ≤ j) (hp : Reconcile.Bundle.Permits (L₁) j H 1 A₂) :
    Reconcile.Timed.Reading h Q₀ r.f₁ lab U s x k := by
  refine ⟨r.volume,hl,H,zero_le_one.trans hH,A₂,σ,⟨hσ.1,hσ.2.le⟩,Relay.Layout.precision a.u,
    ⟨(Relay.Layout.precision_pos _).le,(Relay.Layout.precision_le _).trans (a.u.tuning.narrow.2.trans (by norm_num))⟩,
    D,r.measured.budget,?_,hp,r.evidence.outer⟩
  intro z
  obtain ⟨u,he,_,_⟩ := r.row z.index z.valid
  rw [← he]
  exact u.measured.fine z.bound z.member z.color

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era
end
