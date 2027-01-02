module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Column.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Column.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Permit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Raw.Growth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Charge the physical displacement once against the original untruncated covariance, including its entire observation volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Column

open Critical Filter Finset Reference Network PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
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

open Lag.Translate (Tracks)
open Relay.Record (original radiusCost)

def Travel (Q : TreeJet.Model (↥(Layout.domain m J) → A)) (k : ℕ)
    (V : Word A (J^2) → Direction) (H M : ℝ) :=
  ∀ {p : Site} (h₀ : Layout.initial 0 J ⊆ S₀) (hp : Layout.initial p J ⊆ S₀),
    ‖p‖ ≤ (Layout.size m J:ℝ) →
    ∀ O P : (↥S₀ → A) → Direction, Tracks p O P →
    (∀ y, testNorm k 1 (P y) ≤ exp (H*J)) →
    testNorm k 1 (Q.law (O * Relay.center Q (V ∘ crop (z := 0) (W := box (J^2)) h₀)) -
      Q.law (P * Relay.center Q (V ∘ crop (z := p) (W := box (J^2)) hp))) ≤ exp (-M*J)

theorem travel (h : Layout.Context Q N J B n p R ρ F b ε r) (hi : i ≤ n)
    (hU : Baseline U s (-(j:ℤ))) (hc : Consistent U s (-(j:ℤ)))
    (hE : E (-(J:ℤ)) = U (-(j:ℤ))) (hl : j^2 ≤ J^2)
    (lab : Fin 2 → A → ℝ) (V : ∀ (_ : ℕ) (j : ℕ), X → X → Word A (j^2) → Direction)
    (x y : X) (z : κ) {o : ℕ} (ho : o ≤ k)
    (hv : (B:ℝ)^i*r.val ≤ (width m:ℝ)^J)
    (ht : Travel (table hU S₀ x) k (Potential.Posterior.crop hl (V s j x y)) H
      (radiusCost m + M))
    (hb : ∀ y, testNorm k 1 (observable h hi lab E s x z y) ≤ exp (H*J)) :
    |Lag.Axis.observable b (fun s j u => insertMarked lab U s j u (V s j)) s j
      (Layout.level F.ratio r i) z x y o -
      amount h hi (table hU S₀ x) lab E s x (Potential.Posterior.crop hl (V s j x y)) z o| ≤
        exp (-M*J) := by
  have hB : 0 < (B:ℝ) := F.ratio.property.trans_eq h.plan.ratio
  have hw : |Relay.volume B r.val i| ≤ exp (radiusCost m*J) :=
    Raw.volume_le hB r.property (Nat.cast_pos.mpr (width_pos m)) hv
  have hp : ‖p‖ ≤ (Layout.size m J:ℝ) :=
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) (Layout.level F.ratio r i).property.le)).trans
      (h.plan.zone _ hi).upper
  have hm := ht (Relative.Certificate.accessible (center h)) (Relative.Certificate.accessible h)
    hp _ _ (tracks (center h) h hi z lab E s x) hb
  rw [← axis (center h) hi hU hc hE hl lab V x y z o,
    amount,amount,← map_sub,← mul_sub,coeff_C_mul,abs_mul]
  refine (mul_le_mul hw ((Lag.Translate.coefficient ho).trans hm)
    (abs_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Column
end
