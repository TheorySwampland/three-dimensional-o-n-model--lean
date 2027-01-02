module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Range.Scope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Stop
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Use a single system for each arm. The physical measurement appears as the coefficient of its true outer word at each admitted cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Stop

open Critical Filter Finset MeasureTheory NonGaussian Reference WordJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Sensor Word)
open Network.Eliminate (low)
open TreeJet (Kernel Model)
open Relay.Layout (Context Readout precision)
open Relay.Relative (Certificate)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Real (exp)
open PowerSeries (coeff)
open scoped Classical Topology

attribute [local instance] Panel.finite
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {A κ : Type} [Fintype A] [Nonempty A] [Fintype κ] [DecidableEq κ]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {m N j B n i L n₀ D : ℕ} {p : Site} {R ρ r : Spacing} {K : Channel (width m) A}
    {Λ : FieldLaw 2} {Δ w : ℝ} [FiniteDimensional ℝ (low Λ Δ w)]
    {e : OrthonormalBasis κ ℝ (low Λ Δ w)} {δ θ A₀ C b₀ ε σ α M H : ℝ}
    {F : Flow.Frame κ} {t : Fee κ} {hν : IsFreeBoundaryState betaChi t.ν}
    {h : Context K N j B n p R ρ F t.book ε r}
    {P : Sensor A 0 L} {Q : Model (↥(Layout.domain m j) → A)}
    {f : ℕ → Readout A Direction m N j ρ} {g : ℕ → Readout A ℝ m N j ρ}

open Lag.Axis (scale)
open Fold.Lag.Band (Cut rung)
open Relay.Layout (level Placed)
open Trace.Range (Scope Available)

variable {u T K₀ d q : ℕ} {V : Word A (j^2) → Direction}
    {Y : Spacing → κ → ℕ → ℝ}

def Stored (t : Fee κ) (hν : IsFreeBoundaryState betaChi t.ν)
    (e : OrthonormalBasis κ ℝ (low Λ Δ w)) (K : Channel (width m) A)
    (P : Sensor A 0 L) (Q : Model (↥(Layout.domain m j) → A))
    (F : Flow.Frame κ) (N B D n₀ : ℕ) (R ρ : Spacing) (ε θ A₀ C b₀ δ σ : ℝ)
    (V : Word A (j^2) → Direction) (Y : Spacing → κ → ℕ → ℝ) :=
  ∀ {n : ℕ} {p : Site} {r : Spacing} (h : Context K N j B n p R ρ F t.book ε r),
    (j:ℝ)^(4*N+8) ≤ r.val → (B:ℝ)^n*r.val ≤ (width m:ℝ)^j →
    ∃ f : ℕ → Readout A Direction m N j ρ, ∃ g : ℕ → Readout A ℝ m N j ρ,
    Certificate t hν h P Q f g e D n₀ θ A₀ C b₀ δ ∧
      ∀ i < n, ∀ z o, o ≤ t.k →
        |coeff o ((h.system Q f g).column B r.val (Relay.Record.signal h Q t.k σ V) i z) -
          Y (Layout.level F.ratio r i) z o| ≤ exp (-1*j)

def Marks (F : Flow.Frame κ) (K T j k : ℕ) (α : ℝ) (Y : Spacing → κ → ℕ → ℝ) :=
  ∀ i n, Cut F K T i n → ∀ q : Fin (n+1), ∀ z o, o ≤ k →
    |Y (scale F (rung F i n q) T) z o| ≤ exp (α/2*j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Stop
end
