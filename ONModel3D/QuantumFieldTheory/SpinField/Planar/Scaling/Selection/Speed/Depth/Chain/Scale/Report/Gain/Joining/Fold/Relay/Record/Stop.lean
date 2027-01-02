module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Clock.Terminal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Give every lower coefficient on both actual layers the same stopping estimate and the same centered input. -/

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

variable {A X κ : Type} [Fintype A] [Fintype κ] [MeasurableSpace A]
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

variable [Nonempty A] [DecidableEq κ] [MeasurableSingletonClass A]

def signal (h : Context K N j B n p R ρ F b ε r) (Q : Model (↥(Layout.domain m j) → A))
    (k : ℕ) (σ : ℝ) (V : Word A (j^2) → Direction) :=
  Relay.center Q ((Truncate.cut k (exp (σ*j)) ∘ V) ∘
    crop (z := p) (W := box (j^2)) (Relative.Certificate.accessible h))

def system (h : Context K N j B n p R ρ F b ε r) (Q : Model (↥(Layout.domain m j) → A))
    (g : ℕ → Readout A ℝ m N j ρ) :=
  h.system Q (fun i => Compare.lift (g i)) g

local notation "d₀" => t.fee (Arm.test σ k j) j hj
local notation "S₀" => system h Q g

theorem Row.stop (c : Certificate d₀ hν h α Q (fun i => Compare.lift (g i)) g e
      D n₀ θ A₀ C b₀ a.δ)
    (hσ : 0 < σ) (hm : j+n ≤ l*j) (ha : OnTime a t G Z G j)
    (hz : Z ≤ D₀) (hG : 0 ≤ G) (hβ : 0 < β) (hL : (B:ℝ)^n ≤ R.val*width L)
    (V : Word A (j^2) → Direction) (z : κ) (fineLayer : Bool) :
    ∀ o ≤ k, Lag.Terminal S₀ B r.val ((S₀).outside i z-u.output z fineLayer)
      (signal h Q k σ V) i o ((d₀).rate B) (Clock.start d₀ σ j r*(d₀).rate B^i)
      (Clock.positive d₀ σ j) (Clock.scalar d₀ σ j a.c G Z (tolerance F r i G β)) 0 := by
  obtain ⟨hr,hl,hf⟩ := u.cost fineLayer
  obtain ⟨he,he'⟩ := tolerance_le h hi hG hβ
  exact Clock.terminal (a := a) (t := t) (hj := hj) c hi hσ hm ha u.resolved hz
    hr hL he he' hl hf V z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record
end
