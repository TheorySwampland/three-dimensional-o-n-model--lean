module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Bound
import Mathlib.Tactic.Positivity

/-! Use one terminal certificate to bound the arms and the initial remainder against any admissible exterior reading. -/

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
    {t : Budget a.u k l M σ} {hj : 1 ≤ j}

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
local notation "P₀" => price d₀ H
local notation "A₁" => H*exp (4*σ*j)

theorem bound (c : Certificate d₀ hν h α Q f g e D n₀ θ A₀ C b₀ a.δ)
    (hσ : 0 < σ) (hj₀ : j₀ ≤ j)
    (u : TreeJet.Entry.Bundle K j₀ (j₀ * TreeJet.Entry.cost 1 j₀) U T)
    (hz : U ⊆ (Z₀ : Set Site)ᶜ) (hH : 1 ≤ H) (hv : ∀ i, testNorm k 1 (v i) ≤ H)
    (hm : j+n ≤ l*j) (ha : OnTime a t G Z G j)
    (hp : P₀ ≤ exp (M*j)) (hq : H ≤ exp (M*j))
    (hi : first d₀ H σ j r ≤ A₁) (hl : later d₀ H σ j ≤ A₁)
    (hc : ∀ i, ∀ hi : i ≤ n, ∀ z o, o ≤ k →
       |coeff o (Lag.observed (Record.system h Q g₁) B r.val
         ((h.outside hi (f i) (g i) z).value) X₁ i)| ≤ exp (4*σ*j)) :
    ∀ q ≤ k, Estimate S₁ B r.val (report T v) X₁ n q ((B:ℝ)^3*a.a.r) A₁ := by
  have hs := (ha.2 hj (Arm.test σ k j)).2.2.2.1
  have he := fare (a := a) (t := t) (hj := hj) c hσ hj₀ u hz (zero_le_one.trans hH) hv
  have ht := t.paid (Arm.test σ k j) hj hp hq
  have h₀ := c.stop (le_refl n) hσ rfl hm hs V (he k le_rfl) ht (he 0 (Nat.zero_le _)) ht
  have hr := mul_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) B) 3) a.a.pos.le
  intro q hq'
  specialize h₀ q hq'
  rw [← mul_assoc (exp (σ*j))] at h₀
  refine estimate hr h₀ hi hl (scalar_le hσ (by positivity) hl) ?_
  intro i hi' z o ho
  exact (column (g := g₁) hc i hi' z o (ho.trans hq')).trans
    (le_mul_of_one_le_left (Real.exp_pos _).le hH)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
