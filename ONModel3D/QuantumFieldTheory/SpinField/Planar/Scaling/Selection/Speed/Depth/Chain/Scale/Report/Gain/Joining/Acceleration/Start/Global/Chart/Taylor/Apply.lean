module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Taylor.Composition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Arc.Convolution
import Mathlib.Tactic.Positivity

/-! A moving bounded linear observable and the velocity it acts on use a common coefficient budget. The number of summands is absorbed before the spatial sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Taylor

open Shield.Frontier.Letter.Activation.Record.Arc (coeff expands)
open Residue (Expands coeffApply)
open Filter Finset
open scoped Classical Topology

variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {x : ℝ → E} {y : ℝ → F} {z : E} {C D : ℝ}
set_option maxHeartbeats 900000

variable
    {A : ℝ → E →L[ℝ] F}

theorem coefficient_apply [CompleteSpace F] (hA : AnalyticAt ℝ A 0) (hx : AnalyticAt ℝ x 0) :
    coeff 0 (fun t => A t (x t)) = coeffApply (coeff 0 A) (coeff 0 x) :=
  (expands (Network.Flow.analytic_apply hA hx)).unique ((expands hA).apply (expands hx)) .rfl

theorem apply_price [CompleteSpace F] (hC : 1 ≤ C) (hA : AnalyticAt ℝ A 0) (hx : AnalyticAt ℝ x 0)
    (ha : Priced C A) (hp : Priced C x) :
    Priced (2*(C*C)) (fun t => A t (x t)) := by
  intro k
  rw [coefficient_apply hA hx,coeffApply]
  have hc := zero_lt_one.trans_le hC
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b := ∑ _j ∈ range (k+1), C^(k+2)) (sum_le_sum fun j hj => ?_) ?_
  · refine ((coeff 0 A j).le_opNorm _).trans ?_
    refine (mul_le_mul (ha j) (hp (k-j)) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [← pow_add,show j + 1 + (k-j+1) = k+2 from by
      have hh := mem_range.mp hj
      omega]
  rw [sum_const,card_range,nsmul_eq_mul,mul_pow,← pow_two C,← pow_mul]
  have h₁ : ((k+1:ℕ):ℝ) ≤ 2^(k+1) := by exact_mod_cast (Nat.lt_two_pow_self (n := k+1)).le
  exact mul_le_mul h₁ (pow_le_pow_right₀ hC (by omega)) (pow_nonneg hc.le _) (by positivity)

theorem variable_price [CompleteSpace H] {U : E → F →L[ℝ] H}
    (hU : AnalyticAt ℝ U z) (hC : 1 ≤ C) :
    ∃ D ≥ (1:ℝ), ∀ (x : ℝ → E) (v : ℝ → F), AnalyticAt ℝ x 0 →
      AnalyticAt ℝ v 0 → x 0 = z → Priced C x → Priced C v →
      Priced D (fun t => U (x t) (v t)) := by
  obtain ⟨K,hK,h⟩ := composition hU hC
  have hM : 1 ≤ max K C := hK.trans (le_max_left ..)
  refine ⟨2*(max K C*max K C),
    one_le_mul_of_one_le_of_one_le one_le_two (one_le_mul_of_one_le_of_one_le hM hM),?_⟩
  intro x v hx hv h₀ hp hq
  exact apply_price hM (hU.comp_of_eq hx h₀) hv
    ((h x hx h₀ hp).mono (zero_le_one.trans hK) (le_max_left ..))
    (hq.mono (zero_le_one.trans hC) (le_max_right ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Taylor
end
