module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Column.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Column.Release
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Recover the true marked insertion at every stop and in every direction of the fixed table. Both error terms include the physical volume. -/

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
    {lab : Fin 2 → A → ℝ} {E : ℤ → Expansion ℕ A X}
    {g : ℕ → Readout A ℝ m N j ρ} {a : Fund ν b D₀ A₀ C b₀ B}
    {t : Budget a.u k l M σ} {hj : 1 ≤ j}


open Recovery.Letter (Word)
open PowerSeries (coeff)
open TreeJet (Baseline Consistent table)

variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {U : ℤ → Expansion ℕ A X} {j₀ : ℕ} {P₀ : ℝ}
    {f₁ : ℕ → Readout A Direction m N j ρ} {g₁ : ℕ → Readout A ℝ m N j ρ}
    (hb : Baseline U s (-(j₀:ℤ))) (hl : j₀^2 ≤ j^2)
    (V : ∀ (_ : ℕ) (j : ℕ), X → X → Word A (j^2) → Direction) (x y : X)

local notation "d₀" => t.fee (Arm.test σ k j) j hj
local notation "Q₀" => table hb (Layout.domain m j) x
local notation "W" => Potential.Posterior.crop hl (V s j₀ x y)
local notation "S₀" => Record.system h Q₀ g
local notation "X₀" => Record.signal h Q₀ k σ W

theorem price (hc : Consistent U s (-(j₀:ℤ))) (hE : E (-(j:ℤ)) = U (-(j₀:ℤ)))
    (c : Certificate d₀ hν h α Q₀ (fun i => Compare.lift (g i)) g e
      D n₀ θ A₀ C b₀ a.δ)
    (hu : ∀ i, ∀ hi : i ≤ n, ∃ u : Marker.Row a hν h hi α Q₀ lab E s x k Z G β σ H A₂ (g i),
      u.fine = f₁ i ∧ u.child = g₁ i)
    (hH : 0 ≤ H) (hσ : 0 < σ)
    (hs : StableLaw K D j k (Arm.test σ k j) (precision a.u) (exp (-A₂*j)) Q₀)
    (ha : Permit a m j σ H A₂ (P₀+1))
    (hv : ∀ i ≤ n, (B:ℝ)^i*r.val ≤ (width m:ℝ)^j)
    (ht : Costs Q₀ k W σ (1+a.u.l*H) (P₀+1)) :
    ∀ i, ∀ hi : i ≤ n, ∀ z o, o ≤ k →
      |coeff o (Lag.observed S₀ B r.val ((h.outside hi (f₁ i) (g₁ i) z).value) X₀ i) -
        Lag.Axis.observable b (fun s j u => Lag.insertMarked lab U s j u (V s j)) s j₀
          (Layout.level F.ratio r i) z x y o| ≤ exp (-P₀*j) := by
  intro i hi z o ho
  obtain ⟨u,hf,hg⟩ := hu i hi
  rw [← hf,← hg,abs_sub_comm]
  have h₁ := travel h hi hb hc hE hl lab V x y z ho (hv i hi) ht.2
    (fun y => (estimate u hH z y).trans ha.growth)
  have h₂ := release (t := t) (hj := hj) u c hH hσ hs ha (hv i hi) W ht.1 z o ho
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans ?_)
  have h₃ : 2 ≤ exp (j:ℝ) := (by linarith only [Nat.one_le_cast (α := ℝ) |>.mpr hj] :
    (2:ℝ) ≤ (j:ℝ)+1).trans (Real.add_one_le_exp _)
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Column
end
