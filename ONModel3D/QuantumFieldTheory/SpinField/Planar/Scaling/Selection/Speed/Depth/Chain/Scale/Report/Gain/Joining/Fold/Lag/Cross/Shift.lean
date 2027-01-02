module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Cross.Fine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Translate.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Radius
import Mathlib.Tactic.Ring

/-! Use the original fine measurement at center zero and charge the full volume to the common translation error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Cross

open Critical Filter Finset Reference Network PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Network.Flow.Mark (Book)
open TreeJet (late table Baseline Consistent)
open Relay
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

variable [Nonempty A]
    {h₀ : Layout.Context Q N j B n 0 R ρ F b ε r}
    {h : Layout.Context Q N j B n p R ρ F b ε r} {d o : ℕ} {H : ℝ}

def Accurate (F : Flow.Frame κ) (j : ℕ) := exp (-(3*Real.log F.period+1)*j)

theorem volume_cost (F : Flow.Frame κ) (d j : ℕ) :
    |(Axis.scale F d j).val^3| * Accurate F j ≤ exp (-1*j) := by
  rw [Accurate,abs_of_pos (pow_pos (Axis.scale F d j).property _)]
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Axis.scale F d j).property.le (Band.below_top F d j) _)
    (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_log F.period_pos,← Real.exp_natCast_mul,← Real.exp_natCast_mul,
    Real.log_exp,← Real.exp_add]
  congr 1
  push_cast
  ring

theorem shift (hi : i ≤ n) (hp₀ : ‖(0:Site)‖ ≤ width m) (hp : ‖p‖ ≤ width m)
    (hU : Baseline U s (-(j:ℤ))) (hc : Consistent U s (-(j:ℤ)))
    (hB : F.ratio.val = B) (hd : Layout.level F.ratio r i = Axis.scale F d j)
    (V : ∀ (_ : ℕ) (j : ℕ), X → X → Word A (j^2) → Direction)
    (z : κ) (ho : o ≤ k)
    (hs :
      let T := table hU (Layout.domain m j) x
      testNorm k 1
        (T.law (Record.observable h₀ hi hp₀ lab U s x z true * Record.original h₀ T (V s j x y)) -
         T.law (Record.observable h hi hp lab U s x z true * Record.original h T (V s j x y)))
        ≤ Accurate F j) :
    |Axis.observable b (fun s j u => insertMarked lab U s j u (V s j)) s j
        (Axis.scale F d j) z x y o -
      Record.amount h hi hp (table hU (Layout.domain m j) x) lab U s x
        (V s j x y) z true o| ≤ exp (-1*j) := by
  rw [← hd,← fine h₀ hi hp₀ hB hU hc lab V x y z o,Record.amount,Record.amount,
    volume hB,hd,← map_sub,← mul_sub,coeff_C_mul,abs_mul]
  exact (mul_le_mul_of_nonneg_left ((Translate.coefficient ho).trans hs) (abs_nonneg _)).trans
    (volume_cost F d j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Cross
end
