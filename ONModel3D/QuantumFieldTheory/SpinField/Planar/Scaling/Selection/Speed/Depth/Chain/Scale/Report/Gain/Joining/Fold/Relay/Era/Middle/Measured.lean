module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Allowance

/-! Obtain the geometric majorant for the actual exterior after subtracting its full vacuum on the same ambient signed table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle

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
set_option maxHeartbeats 350000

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
    {t : Budget a.u k l 2 σ} {hj : 1 ≤ j}

open Recovery.Letter (Word)
open Relay.Record (signal)
variable [Nonempty A] [DecidableEq κ] [MeasurableSingletonClass A]
    {f : ℕ → Readout A Direction m N j ρ}

local notation "d₀" => t.fee (Arm.test σ k j) j hj


open TreeJet (report fare_reference)
open Layout (level height)
attribute [local instance] Panel.finite

variable {I : Type} [Fintype I] {T : Kernel (↥(Layout.domain m j) → A) I}
    {U : Set Site} {j₀ : ℕ} {v : I → Direction}

local notation "Y" => h.plan.panel h.interior α
local notation "Z₀" => TreeJet.Layout.outer m (j^N) (Relay.Layout.height R (Relay.Layout.level F.ratio r n)) p
local notation "S₁" => h.system Q f g


open PowerSeries (coeff)
variable {g₁ : ℕ → Readout A ℝ m N j ρ} {V : Word A (j^2) → Direction}
local notation "X₁" => signal h Q k σ V

variable {d : ℕ} {W E₁ δ : ℝ}

theorem measured (c : Certificate d₀ hν h α Q f g e D n₀ θ A₀ C b₀ a.δ)
    (hσ : 0 < σ) (hj₀ : j₀ ≤ j)
    (u : TreeJet.Entry.Bundle K j₀ (j₀ * TreeJet.Entry.cost 1 j₀) U T)
    (hz : U ⊆ (Z₀ : Set Site)ᶜ)
    (hv : ∀ i, testNorm k 1 (v i) ≤ exp (E₁*W+δ*j₀))
    (hm : j+n ≤ l*j) (ha : OnTime a t G Z G j)
    (hf : Funded (Record.ticket (a := a) t) d B j σ) (hr : r.val ≤ B*(j:ℝ)^d)
    (hW : 0 ≤ W) (hE : 0 ≤ E₁) (hp : (E₁+3)*W ≤ j)
    (hδ : δ*j₀ ≤ W) (hs : σ*j ≤ W) (hχ : 3+precision a.u ≤ exp W)
    (hc : ∀ i, ∀ hi : i ≤ n, ∀ z o, o ≤ k →
       |coeff o (Lag.observed (Record.system h Q g₁) B r.val
         ((h.outside hi (f i) (g i) z).value) X₁ i)| ≤ exp (4*σ*j)) :
    ∀ q ≤ k, Estimate S₁ B r.val (remove Q (report T v)) X₁ n q ((B:ℝ)^3*a.a.r)
      (allowance E₁ W * exp (4*σ*j)) := by
  have he := offset_price (a := a) (t := t) (hj := hj) (Q := Q) (v := v)
    (H := exp (E₁*W+δ*j₀)) c hσ hj₀ u (Real.exp_pos _).le hv
  have hl := allowance_one hE hW
  have hu := allowance_le hp
  have hu' : allowance E₁ W ≤ exp (2*j) :=
    hu.trans (Real.exp_le_exp.mpr (le_mul_of_one_le_left (Nat.cast_nonneg _) one_le_two))
  have price₁ : price d₀ (allowance E₁ W) ≤ exp (2*j) := hf.price_le _ hu
  have first₁ : first d₀ (allowance E₁ W) σ j r ≤ allowance E₁ W * exp (4*σ*j) :=
    hf.first_le r hr _ hl
  have later₁ : later d₀ (allowance E₁ W) σ j ≤ allowance E₁ W * exp (4*σ*j) :=
    hf.later_le _ hl
  have ho : ∀ i, testNorm k 1 (offset Q T v i) ≤ allowance E₁ W :=
    fun i => (he i).trans (allowance_charge (G := E₁) hδ hs hχ)
  rw [← removed Q T v]
  exact bound (a := a) (t := t) (hj := hj) (Q := Q) (v := offset Q T v)
    (V := V) (g₁ := g₁) (H := allowance E₁ W) (G := G) (Z := Z)
    c hσ hj₀ u hz hl ho hm ha price₁ hu' first₁ later₁ hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
