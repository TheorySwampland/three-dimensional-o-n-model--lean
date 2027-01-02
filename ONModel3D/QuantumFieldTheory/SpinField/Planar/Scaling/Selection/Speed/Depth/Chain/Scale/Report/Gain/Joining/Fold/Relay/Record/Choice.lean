module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Table
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Use the same chosen row for either original layer, without making any new sensor selection. -/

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

variable {hi : i ≤ n} {g₀ : Readout A ℝ m N j ρ}
    (u : Row a hν h hi hp α Q lab E s x k P Z G β σ H A₂ τ g₀)

namespace Row

def signed (fineLayer : Bool) := if fineLayer then u.fine else u.coarse

def scalar (fineLayer : Bool) := if fineLayer then u.child else u.parent

def output (z : κ) (fineLayer : Bool) :=
  (h.outside hi (u.signed fineLayer) (u.scalar fineLayer) z).value

theorem cost (fineLayer : Bool) :
    Restore.Terminal.Close h hi α Q (u.scalar fineLayer) g₀ G (tolerance F r i G β) ∧
    Layout.Leg p b.unit (Layout.level F.ratio r i) (u.signed fineLayer) (u.scalar fineLayer)
      D₀ (precision a.u) k (Arm.test σ k j) ∧
    Layout.Fixed p b.unit (Layout.level F.ratio r i) (u.signed fineLayer) (u.scalar fineLayer) := by
  cases fineLayer
  · exact ⟨u.second,u.measured.raised,u.measured.raised_zero⟩
  exact ⟨u.first,u.measured.child,u.measured.child_zero⟩

end Row

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record
end
