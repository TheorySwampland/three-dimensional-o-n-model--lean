module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Compare.Bundle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Relative.Initial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Recover the untruncated measurement and estimate each of the two original outer words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record

open Critical Filter Finset MeasureTheory NonGaussian Reference WordJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open Network.Eliminate (low)
open Network.Flow.Mark (Book)
open TreeJet (Kernel Model Measured Residual Transferable StableLaw)
open Relay.Layout (Context Readout wall precision)
open Relay.Relative (Certificate)
open Relay.Clock (Fund)
open Real (exp)
open scoped Classical Topology Matrix

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {A X κ : Type} [Fintype A] [Fintype κ]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N j B n i L n₀ D l k P s : ℕ} {p : Site} {R ρ r : Spacing} {K : Channel (width m) A}
    {Λ : FieldLaw 2} {Δ w : ℝ} [FiniteDimensional ℝ (low Λ Δ w)]
    {e : OrthonormalBasis κ ℝ (low Λ Δ w)}
    {θ A₀ C b₀ ε G Z D₀ M σ β χ H A₂ τ : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {F : Flow.Frame κ} {b : Book κ} {h : Context K N j B n p R ρ F b ε r}
    {α : Sensor A 0 L} {Q : Model (↥(Layout.domain m j) → A)}
    {lab : Fin 2 → A → ℝ} {E : ℤ → Expansion ℕ A X} {x : X}
    {g : ℕ → Readout A ℝ m N j ρ} {a : Fund ν b D₀ A₀ C b₀ B}
    {hp : ‖p‖ ≤ width m}

variable {hi : i ≤ n}
    (u : Row a hν h hi hp α Q lab E s x k P Z G β σ H A₂ τ (g i))


open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open TreeJet (report)
open PowerSeries (coeff)

def original (h : Context K N j B n p R ρ F b ε r) (Q : Model (↥(Layout.domain m j) → A))
    (V : Word A (j^2) → Direction) :=
  Relay.center Q (V ∘ crop (z := p) (W := box (j^2)) (Certificate.accessible h))

def observable (h : Context K N j B n p R ρ F b ε r) (hi : i ≤ n) (hp : ‖p‖ ≤ width m)
    (lab : Fin 2 → A → ℝ) (E : ℤ → Expansion ℕ A X) (s : ℕ) (x : X)
    (z : κ) (fineLayer : Bool) :=
  if fineLayer then Compare.raw b z (fun w => Compare.fine h hi z w lab E s x)
  else Compare.raw b z (fun w => Compare.coarse h hi z w hp lab E s x)

def amount (h : Context K N j B n p R ρ F b ε r) (hi : i ≤ n) (hp : ‖p‖ ≤ width m)
    (Q : Model (↥(Layout.domain m j) → A))
    (lab : Fin 2 → A → ℝ) (E : ℤ → Expansion ℕ A X) (s : ℕ) (x : X)
    (V : Word A (j^2) → Direction) (z : κ) (fineLayer : Bool) (o : ℕ) :=
  coeff o (PowerSeries.C (Relay.volume B r.val i) * Q.law
    (observable h hi hp lab E s x z fineLayer * original h Q V))

include u in
theorem Row.estimate (hH : 0 ≤ H) (z : κ) (fineLayer : Bool) (y : ↥(Layout.domain m j) → A) :
    testNorm k 1 (observable h hi hp lab E s x z fineLayer y) ≤ a.u.H*exp (H*j)^a.u.l := by
  have hu := Compare.aggregate h hi z u.measured a.u.budget hH y
  cases fineLayer
  · exact hu.2
  exact hu.1

variable [Nonempty A]

theorem Row.replace (hH : 0 ≤ H) (hσ : 0 < σ) (hd : TreeJet.Layout.budget m N ≤ D)
    (hs : StableLaw K D j k (Arm.test σ k j) (precision a.u) (exp (-A₂*j)) Q)
    (Y : (↥(Layout.initial p j) → A) → Direction)
    (hY : ∀ o, testNorm k (Arm.test σ k j) (Y o) ≤ 6*exp (σ*j)) (z : κ) (fineLayer : Bool) :
    let U := (h.plan.zone i hi).placed.first (h.plan.zone i hi).inserted A
    testNorm k (Arm.test σ k j)
      (Q.law (observable h hi hp lab E s x z fineLayer * report U Y) -
        Q.law (u.output z fineLayer * report U Y)) ≤
      a.u.H * Compare.loss a.u.l (exp (H*j)) (6*exp (σ*j)) (precision a.u)
        (exp (-A₂*j)*exp (σ*j)) := by
  have hu := Compare.substitute h hi z u.measured a.u.budget hH hd hs hσ
    (Layout.precision_pos a.u).le Y (by positivity) hY
  cases fineLayer
  · exact hu.2
  exact hu.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record
end
