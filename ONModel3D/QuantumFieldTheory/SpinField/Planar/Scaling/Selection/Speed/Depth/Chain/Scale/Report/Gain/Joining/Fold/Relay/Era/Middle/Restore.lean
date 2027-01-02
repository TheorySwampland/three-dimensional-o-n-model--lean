module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Crop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Allowance
import Mathlib.Tactic.Linarith

/-! Keep the physical exterior pairing unchanged during vacuum subtraction. The insertion is truncated only after the exterior was chosen. -/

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
    {t : Budget a.u k l M σ} {hj : 1 ≤ j}

open Recovery.Letter (Word)
open Relay.Record (signal)
variable
    {f : ℕ → Readout A Direction m N j ρ}

local notation "d₀" => t.fee (Arm.test σ k j) j hj


open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open TreeJet (report)

variable {I : Type} [Fintype I] {T : Kernel (↥(Layout.domain m j) → A) I}
    {U : Set Site} {j₀ : ℕ} {v : I → Direction} {V : Word A (j₀^2) → Direction}
    {E₀ H₀ : ℝ} {Y : Direction}

local notation "p₀" => Relative.Certificate.accessible h


variable {E₁ δ W : ℝ}

omit [Fintype κ] in
theorem restore (hj₀ : j₀ ≤ j)
    (hp : StatisticalMechanics.move p (box (j₀^2)) ⊆ Layout.domain m j)
    (u : TreeJet.Entry.Bundle K j₀ (j₀ * TreeJet.Entry.cost 1 j₀) U T)
    (hW : 0 ≤ W) (hδ : δ*j₀ ≤ W) (hh : (E₁+3)*W ≤ j) (hH : 1 ≤ H₀)
    (hv : ∀ i, testNorm k 1 (v i) ≤ exp (E₁*W+δ*j₀))
    (he : testNorm k 1 (Y - Q.law (report T v * Relay.center Q (V ∘ crop hp))) ≤ E₀)
    (ht : Epoch.Returns Q k (Potential.Posterior.crop (Nat.pow_le_pow_left hj₀ 2) V) σ H₀ M) :
    testNorm k 1 (Y - Q.law (remove Q (report T v) * signal h Q k σ
      (Potential.Posterior.crop (Nat.pow_le_pow_left hj₀ 2) V))) ≤ E₀ + exp (-M*j) := by
  have hu : E₁*W+δ*j₀ ≤ H₀*j := by
    refine le_trans ?_ (le_mul_of_one_le_left (Nat.cast_nonneg _) hH)
    linarith only [hδ,hW,hh]
  rw [signal,unchanged]
  exact cropped (h := h) hj₀ hp u (fun i => (hv i).trans (Real.exp_le_exp.mpr hu)) he ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
