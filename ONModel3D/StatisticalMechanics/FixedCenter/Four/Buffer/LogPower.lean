module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Buffer.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Absolute logarithmic moments follow from the moments of orders
one and minus one. The estimate also holds at zero with Lean's
convention there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Buffer

open MeasureTheory Window

variable {β Δ : ℝ} {m : ℕ}

def logMoment (β : ℝ) (n : ℕ) :=
  (1 + moment β 1 + moment β (-1)) * n.factorial

theorem logMoment_pos (hβ : 0 < β) (n : ℕ) : 0 < logMoment β n := by
  have := moment_pos hβ 1
  have := moment_pos hβ (-1)
  unfold logMoment
  positivity

theorem log_le (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    |Real.log x|^n ≤ (1 + x^(1:ℝ) + x^(-1:ℝ)) * n.factorial := by
  refine (div_le_iff₀ (by positivity : (0:ℝ) < n.factorial)).mp ?_
  refine (Real.pow_div_factorial_le_exp _ (abs_nonneg _) n).trans ?_
  rw [Real.rpow_one, Real.rpow_neg_one]
  rcases hx.eq_or_lt with h | h
  · simp [← h]
  rcases le_total 0 (Real.log x) with h' | h'
  · rw [abs_of_nonneg h', Real.exp_log h]
    linarith only [inv_pos.mpr h]
  rw [abs_of_nonpos h', Real.exp_neg, Real.exp_log h]
  linarith

theorem log_of_moment {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℂ} (hf : Measurable f)
    (hm : ∀ {p : ℝ}, -2 < p → Integrable (fun x => ‖f x‖^p) μ ∧
      (∫ x, ‖f x‖^p ∂μ) ≤ moment β p) (n : ℕ) :
    Integrable (fun x => |Real.log ‖f x‖|^n) μ ∧
    (∫ x, |Real.log ‖f x‖|^n ∂μ) ≤ logMoment β n := by
  obtain ⟨hi,hu⟩ := hm (p := 1) (by norm_num)
  obtain ⟨hj,hv⟩ := hm (p := -1) (by norm_num)
  have hk := (integrable_const 1).fun_add hi
  refine comparison (hf.norm.log.abs.pow_const n) (fun _ => by positivity)
    (fun x => log_le n _ (norm_nonneg _)) ((hk.fun_add hj).mul_const _) ?_
  rw [integral_mul_const, integral_add hk hj, integral_add (integrable_const _) hi,
    integral_const, probReal_univ, one_smul]
  exact mul_le_mul_of_nonneg_right (add_le_add (add_le_add_right hu _) hv) (by positivity)

theorem center_log (m : ℕ) (Δ : ℝ) (hβ : 0 < β) (l : Bool) (n : ℕ) :
    Integrable (fun x => |Real.log ‖x.1 l‖|^n) (law β m Δ) ∧
    (∫ x, |Real.log ‖x.1 l‖|^n ∂law β m Δ) ≤ logMoment β n :=
  log_of_moment (center_preserving β m Δ l).measurable (fun hp => center_moment m Δ hβ hp l) n

theorem leaf_log (hβ : 0 < β) (hΔ : 0 < Δ) (hm : (m:ℝ)*Δ ≤ threshold β)
    (i : Arm) (j : Fin m) (n : ℕ) :
    Integrable (fun x => |Real.log ‖x.2 i j‖|^n) (law β m Δ) ∧
    (∫ x, |Real.log ‖x.2 i j‖|^n ∂law β m Δ) ≤ logMoment β n :=
  log_of_moment (leaf_preserving β hΔ i j).measurable (fun hp => leaf_moment hβ hΔ hm hp i j) n

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Buffer
end
