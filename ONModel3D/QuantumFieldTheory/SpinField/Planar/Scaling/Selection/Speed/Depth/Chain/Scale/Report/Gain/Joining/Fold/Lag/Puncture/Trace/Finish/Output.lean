module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Trace.Weight.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Initial.Prepared
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Pairing.Ring.Supply
import Mathlib.Tactic.Positivity

/-! Evaluate the two-arm bound on the same physical reports and restore the actual color singled out by the original word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace.Finish

open Critical Filter Reference TreeJet WordJet
open Real (exp)
open Relay.Layout (Placed domain)
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg)
open Fold.Density.Pairing.Ring (actual Supply)
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s j N B m L k c P L₀ : ℕ} {p v : Site}
    {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
    {β : Group3 →* Equiv.Perm A} {π : Sensor A 0 L} {ν : State}
    {U : ℤ → Expansion ℕ A X} {ε θ τ μ C G δ M N₁ σ D : ℝ}
    {mark : Fin 2 → A → ℝ} {w : Expense.Price ν m ε} {x y : X}

attribute [local instance] Ring.finite

local notation "H₀" => Weight.bound c L₀ G
local notation "η₀" => exp (-Weight.target H₀ δ*j)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem output (hb : Baseline U s (-(j:ℤ))) (V : X → X → Word A (j^2) → Direction)
    (hw : Weight.Controls w k c P L₀ j μ C G δ M N₁ σ D)
    (hu : Supply w hc β π (table hb (domain m (c*j)) x) N B k (Arm.test θ k j) η₀ M N₁)
    {d R : ℕ} (i : Fin 2) (hv : ‖v‖ ≤ exp (L₀*(j:ℝ)))
    (hR : 0 < R) (hd : R ≤ d) (hC : (d:ℝ) ≤ C*R)
    (hl : (Merge.small P j v:ℝ) ≤ (j:ℝ)^(P+1)*max ‖v‖ 1)
    (hD : D*(Merge.small P j v:ℝ) ≤ R)
    (hz : p ∈ domain m (c*j))
    (ht : StatisticalMechanics.move (p+v) (box (j^2)) ⊆ domain m (c*j))
    (u : Placed m N (c*j) (Merge.small P j v) p)
    (z : Placed m N (c*j) R p)
    (hi :
      let Q := table hb (domain m (c*j)) x
      let Z₀ := Relay.center Q ((Relay.Truncate.cut k (exp (τ*j)) ∘ V x y) ∘ crop ht)
      let inv := Relay.Positive.divisor mark U s (-(j:ℤ)) x d
      let Z := exp (μ*j)*(leg ν (width L*Merge.small P j v)/leg ν (width L*d))
      Initial.Predictions Q (actual hc β π u) k (Arm.test θ k j) η₀ (exp (G*j))
        Z (Z*((max ‖v‖ 1)^3)⁻¹) (fun i a => Exchange.Lift.read mark inv i (a ⟨p,hz⟩)) Z₀) :
    Merge.Outputs hb mark V x y k c N τ θ (8*μ) σ H₀ δ hc p v d R i hz ht z := by
  obtain ⟨g,f,hg,hf,hG,hF⟩ := hi
  let Y := fun a (ha : Placed m N (c*j) a p) => actual hc β π ha
  have hA : Route.Available w (table hb (domain m (c*j)) x) Y k L (Arm.test θ k j) η₀ M N₁ :=
    fun {_ _} a b h => hu.step a b h
  obtain ⟨f',g',he⟩ := hw hR hd hC (le_max_right ‖v‖ 1)
    (max_le hv (Real.one_le_exp (by positivity))) hl hD hu.stage.exponent
    (show 0 < Arm.test θ k j from Real.exp_pos _) hA u z hf hg
      (fun i => (hF i).trans_eq (mul_comm ..)) hG
  exact ⟨f' i,g' i,he i⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace.Finish
end
