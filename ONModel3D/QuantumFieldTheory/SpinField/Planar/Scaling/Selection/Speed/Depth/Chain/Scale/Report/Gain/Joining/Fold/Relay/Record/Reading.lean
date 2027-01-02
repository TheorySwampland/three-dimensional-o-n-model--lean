module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Original
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Stop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Raw.Fee
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Use the same centered signal on the first cell in the terminal estimate and in the real substitution. -/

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
open Relay.Relative (Certificate Resolution Accuracy)
open Relay.Clock (Fund Budget OnTime)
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
    {hp : ‖p‖ ≤ width m} {t : Budget a.u k l M σ} {hj : 1 ≤ j}

variable {hi : i ≤ n}
    (u : Row a hν h hi hp α Q lab E s x k P Z G β σ H A₂ τ (g i))


open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open TreeJet (report)
open PowerSeries (coeff)

variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
local notation "d₀" => t.fee (Arm.test σ k j) j hj

theorem Row.reading (c : Certificate d₀ hν h α Q (fun i => Compare.lift (g i)) g e
      D n₀ θ A₀ C b₀ a.δ)
    (hH : 0 ≤ H) (hσ : 0 < σ)
    (hs : StableLaw K D j k (Arm.test σ k j) (precision a.u) (exp (-A₂*j)) Q)
    (V : Word A (j^2) → Direction) (z : κ) (fineLayer : Bool) :
    testNorm k (Arm.test σ k j)
      (Q.law (observable h hi hp lab E s x z fineLayer * signal h Q k σ V) -
        Q.law (u.output z fineLayer * signal h Q k σ V)) ≤
      Raw.allowance a.u.l a.u.H H σ (precision a.u) A₂ j := by
  let U : (↥(Layout.domain m j) → A) → (↥(Layout.initial p j) → A) :=
    Meet.Reading.project (Certificate.accessible h)
  let Y := Truncate.restricted p (Truncate.cut k (exp (σ*j)) ∘ V)
  have hQ : Q.Faithful (Kernel.reveal U) k (Arm.test σ k j) (precision a.u) (d₀).η :=
    c.first_faithful
  have hf : ∀ y, testNorm k (Arm.test σ k j) (Y y) ≤ exp (σ*j) :=
    Truncate.bound_restricted (Real.exp_pos _).le (TreeJet.test_le hσ k j) (Real.exp_pos _).le V p
  have hc := Certificate.small d₀
  have hy := Truncate.bounded hQ (Layout.precision_pos a.u).le hc (c.precision.trans hc)
    Y (Real.exp_pos _).le hf
  have he : signal h Q k σ V = report (Kernel.reveal U) (Truncate.signal Q U Y) :=
    Truncate.centered Q U Y
  rw [he]
  exact u.replace hH hσ c.budget hs _ hy z fineLayer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record
end
