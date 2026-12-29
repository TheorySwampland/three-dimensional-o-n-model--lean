module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Neutral.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Neutral.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Observed
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Full-state scalar prediction, uniformly along the entire
temperature band. The observed fourth moment is taken under the
same law as the conditional second moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Neutral

open MeasureTheory StatisticalMechanics PhaseDiagram
open Equator.Window.Ramp.Budget.Trial.Relay (cube_inside)
open Equator.Window.Ramp.Budget.Trial.Relay.Angle (continuous_evenLoss)

local notation "Ω" => SpinConfiguration 2

def Decay (δ K : ℝ) : Prop :=
  ∀ (b : Length.Band) (o : Site) (l d : ℕ), 1 ≤ l → l ≤ d →
    let ν := XY.freeState b
    let D := move o (box d)
    let A := move o (box l)
    ∀ (W : Ω → ℝ) (M : ℝ), ScalarTest A W →
      (∫ τ, W τ^4 ∂ν.toMeasure) ≤ M^4 →
      (∫ σ, (project b D W σ - (∫ τ, W τ ∂ν.toMeasure))^2 ∂ν.toMeasure) ≤
        (K * ((l:ℝ)/d)^δ * M)^2

theorem decay : ∃ δ K : ℝ, 1 < δ ∧ δ < 3/2 ∧ 1 ≤ K ∧ Decay δ K := by
  obtain ⟨δ,C,hδ,hδ',hC,he⟩ := loss_rate
  have h₁ := zero_le_one.trans hC
  have hK : 1 ≤ Real.sqrt (6*C) :=
    (Real.le_sqrt zero_le_one (by positivity)).mpr (by linarith only [hC])
  refine ⟨δ,Real.sqrt (6*C),hδ,hδ',hK,?_⟩
  intro b o l d hl hd ν D A W M hW hm
  have ht (σ) := test (b := b) (cube_inside o hd) hW.continuous
    hW.support hW.invariant σ
  have hu := mean_square hW.continuous (continuous_evenLoss b ν D A) ht
    (mul_nonneg h₁ (sq_nonneg _)) (he b o l d hl hd) hm
  refine hu.trans_eq ?_
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  ring

theorem Decay.centered {δ K : ℝ} (h : Decay δ K) (b : Length.Band) (o : Site)
    {l d : ℕ} (hl : 1 ≤ l) (hd : l ≤ d) {W : Ω → ℝ} {M : ℝ}
    (hW : ScalarTest (move o (box l)) W)
    (hz : (∫ τ, W τ ∂(XY.freeState b).toMeasure) = 0)
    (hm : (∫ τ, W τ^4 ∂(XY.freeState b).toMeasure) ≤ M^4) :
    (∫ σ, (project b (move o (box d)) W σ)^2 ∂(XY.freeState b).toMeasure) ≤
      (K * ((l:ℝ)/d)^δ * M)^2 := by
  simpa only [hz,sub_zero] using h b o l d hl hd W M hW hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Neutral
end
