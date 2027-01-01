module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Multiplier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Series
import Mathlib.Tactic.Positivity

/-! A common geometric radius pays the explicit Taylor coefficients of a moving price and the insertion at their joint order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc

open Network Network.Flow Finset Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Residue (Expands coeffApply)
open scoped Classical Topology

variable {W U : Type} [MeasurableSpace W] [MeasurableSpace U]
    {f : ℕ → N U} {T : ℝ → Table.Map W} {t p k A B : ℝ}
    {L : ℝ → ℝ} {P : ℝ → N U →L[ℝ] N W}

theorem moving_bound {M : ℝ} {B : ℝ} {Q : ℕ → N U →L[ℝ] N W}
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hQ : ∀ i, ‖Q i‖ ≤ M * B^i) (hf : ∀ i, ‖f i‖ ≤ A * B^(i+1)) (j : ℕ) :
    ‖coeffApply Q f j‖ ≤ M*A * (2*B)^(j+1) := by
  have hh (i : ℕ) (hi : i ∈ range (j+1)) :
      ‖Q i (f (j-i))‖ ≤ M*A*B^(j+1) := by
    refine ((Q i).le_of_opNorm_le_of_le (hQ _) (hf _)).trans_eq ?_
    rw [mul_mul_mul_comm,← pow_add,← add_assoc,
      Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
  refine (norm_sum_le _ _).trans ((sum_le_sum hh).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul,mul_pow,mul_left_comm]
  have hn : ((j+1:ℕ):ℝ) ≤ 2^(j+1) :=
    (Acceleration.Start.geometric_count j).trans (pow_le_pow_right₀ one_le_two (Nat.le_succ _))
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn (by positivity)) (by positivity)

theorem price_bound {M : ℝ} (φ : U → W) (hφ : Measurable φ)
    {b : ℝ → Table.Map U} (h : AnalyticAt ℝ b t)
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hb : ∀ i, ‖coeff t b i‖ ≤ M * B^i)
    (hf : ∀ i, ‖f i‖ ≤ A * B^(i+1)) (j : ℕ) :
    ‖coeffApply (coeff t (multiplier φ hφ ∘ b)) f j‖ ≤ M*A * (2*B)^(j+1) :=
  moving_bound hM hB hA (fun i => by
    rw [multiplier_coeff φ hφ h]
    exact (by_table_bound φ hφ _).trans (hb i)) hf j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc
end
