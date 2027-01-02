module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Condition.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Condition.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! Use a common coarse moment budget before specifying the determinant precision. The shell weight may be a prediction of the whole exterior word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Condition

open Finset PowerSeries WordJet TreeJet
open scoped Classical

open Actual.Ancestor (BoundedJet)
open Relay.Truncate (baseline)

variable {Ω I J Y : Type} [Fintype Ω] [Fintype I] [Fintype J] [Fintype Y]
    {Q : Model Ω} {k : ℕ} {Z : ℝ}

def Budget (Q : Model Ω) (k : ℕ) (Z : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (P : Kernel Ω I) (n : ℕ), n ≤ (k+1)*36 → Q.price P k n ≤ Z

def Moderate (Q : Model Ω) (k : ℕ) (Z : ℝ) (F : Ω → Direction) :=
  BoundedJet (baseline Q) k 36 (Z*Z) F

def Weight (Q : Model Ω) (T : Kernel Ω Y) (k : ℕ) (Z : ℝ) (e : Y → Direction) :=
  e = 1 ∨ ∃ F, Moderate Q k Z F ∧ e = forecast Q T F

theorem Budget.weight (h : Budget Q k Z) (hZ : 1 ≤ Z) (hk : (k+1:ℝ) ≤ Z)
    {T : Kernel Ω Y} (ht : ∀ o, 0 < Q.charge T o)
    {e : Y → Direction} (he : Weight Q T k Z e) :
    moment Q T k 12 e ≤ 3*Z^84 := by
  rcases he with rfl|⟨F,hF,rfl⟩
  · simp only [moment,Pi.one_apply,test_one,one_pow,mul_one,Q.charge_total]
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hZ)
  let P : Kernel Ω Ω := Kernel.reveal id
  have hr : report P F = F := by rw [Kernel.report_reveal,Function.comp_id]
  have hf : moment Q P k 36 F ≤ Z^72 := by
    have hh := reveal_le id F hr hF
    rwa [← sq,← pow_mul] at hh
  rw [← hr]
  have hp := predicted_moment Q T P ht k F
  have h₀ : Z ≤ Z^72 := le_self_pow₀ hZ (by decide)
  have h₁ := (h T (k*36) (by omega)).trans h₀
  have h₂ := (h (T.join P) 36 (by omega)).trans h₀
  refine hp.trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) hf)
    (by positivity : 0 ≤ (k+1:ℝ)^12)).trans ?_)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hk 12)
    (by positivity : 0 ≤ Z^72 + Z^72 + Z^72)).trans_eq ?_
  ring

set_option maxHeartbeats 800000 in
theorem Budget.ledger_le (h : Budget Q k Z) (hZ : 1 ≤ Z) (hk : (k+1:ℝ) ≤ Z)
    {T : Kernel Ω Y} (ht : ∀ o, 0 < Q.charge T o)
    {P : Kernel Ω I} {V : Kernel Ω J} {e : Y → Direction} {f : I → Direction}
    {g : J → Direction} (he : Weight Q T k Z e)
    (hf : moment Q P k 36 f ≤ Z^72) (hg : moment Q V k 36 g ≤ Z^72) :
    ledger Q T P V k e f g ≤ 10 * Z^84 := by
  have h₀ := le_self_pow₀ hZ (by decide : (84:ℕ) ≠ 0)
  have h₁ := h T (k*12) (by omega)
  have h₂ := h (T.join P) 12 (by omega)
  have h₃ := h (T.join V) 12 (by omega)
  have h₄ := h.weight hZ hk ht he
  have h₅ := moment_short Q P f k
  have h₆ := moment_short Q V g k
  unfold ledger
  linarith only [h₀,h₁,h₂,h₃,h₄,h₅,h₆,hf,hg,one_le_pow₀ hZ (n := 84),
    pow_le_pow_right₀ hZ (by decide : 72 ≤ (84:ℕ))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Condition
end
