module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Fare

/-! Pay the exterior subtraction against the same faithful marginal used by the measured certificate. -/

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



omit [DecidableEq κ] in
theorem offset_price (c : Certificate d₀ hν h α Q f g e D n₀ θ A₀ C b₀ a.δ)
    (hσ : 0 < σ) (hj₀ : j₀ ≤ j)
    (u : TreeJet.Entry.Bundle K j₀ (j₀ * TreeJet.Entry.cost 1 j₀) U T)
    (hH : 0 ≤ H) (hv : ∀ i, testNorm k 1 (v i) ≤ H) (i : I) :
    testNorm k 1 (offset Q T v i) ≤ (3 + precision a.u)*H*exp (σ*j) := by
  have hv₀ := enlarged u hj₀ h.plan.start.exponent hj
  have hf : Q.Faithful T k (Arm.test σ k j) (precision a.u) (exp (-t.c*j)) := by
    refine c.stable (Nat.le_mul_of_pos_left _ ?_) ?_
    · have hd := c.budget
      unfold TreeJet.Layout.budget at hd
      omega
    exact hv₀.sensed.widen ((Nat.le_add_right ..).trans (TreeJet.Entry.paired c.budget h.plan.start.large))
  exact offset_bound hσ hH hv hf (Layout.precision_pos a.u).le (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr t.positive.le) (Nat.cast_nonneg _))) i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
