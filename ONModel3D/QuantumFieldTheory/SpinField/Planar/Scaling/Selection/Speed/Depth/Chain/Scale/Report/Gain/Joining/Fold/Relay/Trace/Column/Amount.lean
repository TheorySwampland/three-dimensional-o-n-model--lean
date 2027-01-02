module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Column.Letter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Marker.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Original
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! The original and predicted outer measurements use identical templates, volume and centering. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Column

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


variable {hi : i ≤ n}
    (u : Marker.Row a hν h hi α Q lab E s x k Z G β σ H A₂ (g i))


open Recovery.Letter (Word)
open Relay.Record (original)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open TreeJet (report)
open PowerSeries (coeff)

def observable (h : Context K N j B n p R ρ F b ε r) (hi : i ≤ n)
    (lab : Fin 2 → A → ℝ) (E : ℤ → Expansion ℕ A X) (s : ℕ) (x : X)
    (z : κ) :=

  Compare.raw b z (fun w => Compare.fine h hi z w lab E s x)

def amount (h : Context K N j B n p R ρ F b ε r) (hi : i ≤ n)
    (Q : Model (↥(Layout.domain m j) → A))
    (lab : Fin 2 → A → ℝ) (E : ℤ → Expansion ℕ A X) (s : ℕ) (x : X)
    (V : Word A (j^2) → Direction) (z : κ) (o : ℕ) :=
  coeff o (PowerSeries.C (Relay.volume B r.val i) * Q.law
    (observable h hi lab E s x z * original h Q V))

include u in
theorem estimate (hH : 0 ≤ H) (z : κ) (y : ↥(Layout.domain m j) → A) :
    testNorm k 1 (observable h hi lab E s x z y) ≤ a.u.H*exp (H*j)^a.u.l := by

  exact Compare.raw_bound z a.u.budget (Real.one_le_exp_iff.mpr (by positivity)) _
    (fun w => bounded h hi z w u.measured) y

variable [Nonempty A]

theorem substitute_word (hH : 0 ≤ H) (hσ : 0 < σ) (hd : TreeJet.Layout.budget m N ≤ D)
    (hs : StableLaw K D j k (Arm.test σ k j) (precision a.u) (exp (-A₂*j)) Q)
    (Y : (↥(Layout.initial p j) → A) → Direction)
    (hY : ∀ o, testNorm k (Arm.test σ k j) (Y o) ≤ 6*exp (σ*j)) (z : κ) :
    let U := (h.plan.zone i hi).placed.first (h.plan.zone i hi).inserted A
    testNorm k (Arm.test σ k j)
      (Q.law (observable h hi lab E s x z * report U Y) -
        Q.law ((h.outside hi u.fine u.child z).value * report U Y)) ≤
      a.u.H * Compare.loss a.u.l (exp (H*j)) (6*exp (σ*j)) (precision a.u)
        (exp (-A₂*j)*exp (σ*j)) := by

  have h₁ : 1 ≤ exp (H*j) := Real.one_le_exp_iff.mpr (by positivity)
  have h₂ : 0 ≤ exp (-A₂*j)*exp (σ*j) := by positivity
  have h₃ : 0 ≤ 6*exp (σ*j) := by positivity
  exact Compare.raw_sub h hi z a.u.budget h₁ h₃ (Layout.precision_pos a.u).le h₂ _ Y
    (fun w => substitute h hi z w u.measured hd hs hσ hH (Layout.precision_pos a.u).le Y h₃ hY)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Column
end
