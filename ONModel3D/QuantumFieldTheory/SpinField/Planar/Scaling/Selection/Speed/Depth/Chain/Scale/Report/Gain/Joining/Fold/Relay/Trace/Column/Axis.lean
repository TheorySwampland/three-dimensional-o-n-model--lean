module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Column.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Cross.Fine

/-! Read the original axis observable exactly at the origin of the enlarged finite volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Column

open Critical Filter Finset Reference Network PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Network.Flow.Mark (Book)
open TreeJet (late table Baseline Consistent)
open Fold.Lag (normalize insertMarked core product)
open Real (exp)
open scoped Classical Topology

variable {A X κ : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K N j m B i n s k : ℕ} {F : Flow.Frame κ} {b : Book κ} {Q : Channel (width m) A}
    {p : Site} {R ρ r : Spacing} {ε M : ℝ}
    {U : ℤ → Expansion ℕ A X} {l : Filter ℕ} {T : ℕ → ℕ}
    {lab : Fin 2 → A → ℝ} {x y : X}
    {V : ∀ j : ℕ, Recovery.Letter.Word A (j^2) → Direction}
open Recovery.Letter (Word)

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

open Exchange.Lift (view)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
variable [Nonempty A]

variable {E : ℤ → Expansion ℕ A X} {J : ℕ}
    {h : Layout.Context Q N J B n p R ρ F b ε r}
    {h₀ : Layout.Context Q N J B n 0 R ρ F b ε r}
    {H : ℝ}

local notation "S₀" => Layout.domain m J

theorem axis (h : Layout.Context Q N J B n 0 R ρ F b ε r) (hi : i ≤ n)
    (hU : Baseline U s (-(j:ℤ))) (hc : Consistent U s (-(j:ℤ)))
    (hE : E (-(J:ℤ)) = U (-(j:ℤ))) (hl : j^2 ≤ J^2)
    (lab : Fin 2 → A → ℝ) (V : ∀ (_ : ℕ) (j : ℕ), X → X → Word A (j^2) → Direction)
    (x y : X) (z : κ) (o : ℕ) :
    amount h hi (table hU S₀ x) lab E s x (Potential.Posterior.crop hl (V s j x y)) z o =
    Lag.Axis.observable b (fun s j u => insertMarked lab U s j u (V s j)) s j
      (Layout.level F.ratio r i) z x y o := by
  rw [amount,observable,Lag.Cross.volume h.plan.ratio,Lag.Cross.lines,
    Lag.Axis.observable,Lag.Axis.rear,mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [origin h hi z w lab hU hc hE hl (V s j) x y,Lag.Cross.code,coeff_C_mul,mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Column
end
