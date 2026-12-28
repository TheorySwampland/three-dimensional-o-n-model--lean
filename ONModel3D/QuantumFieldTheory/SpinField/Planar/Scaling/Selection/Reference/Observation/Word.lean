module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Form
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A microscopic product of real magnetic readings is approximated by
bounded functions of exactly the same windows. The continuous extension
at parameter zero gives the unbounded product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Observation

open Real MeasureTheory
open NonGaussian.Pairing (IntegrableWords)

def sine (ε x : ℝ) : ℝ := x * sinc (ε*x)

theorem sine_eq {ε : ℝ} (he : ε ≠ 0) (x : ℝ) : sine ε x = sin (ε*x) / ε := by
  by_cases hx : x = 0
  · simp [sine, hx]
  rw [sine, sinc_of_ne_zero (mul_ne_zero he hx)]
  field_simp

theorem sine_le (ε x : ℝ) : |sine ε x| ≤ |x| := by
  rw [sine, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_sinc_le_one _)

theorem sine_bound {ε : ℝ} (he : 0 < ε) (x : ℝ) : |sine ε x| ≤ ε⁻¹ := by
  rw [sine_eq he.ne', abs_div, abs_of_pos he, ← one_div]
  exact div_le_div_of_nonneg_right (abs_sin_le_one _) he.le

def word (ε : ℝ) (u : List (SpinTest 2)) (ω : Field 2) :=
  (u.map (fun f => sine ε (ω f))).prod

theorem plain (u : List (SpinTest 2)) (ω : Field 2) :
    word 0 u ω = (u.map ω).prod := by simp [word, sine]

theorem continuous_word (ε : ℝ) (u : List (SpinTest 2)) : Continuous (word ε u) := by
  induction u with
  | nil => exact continuous_const
  | cons f u ih =>
    have h : Continuous (fun ω : Field 2 => ω f) := continuous_eval_const f
    exact (h.mul (continuous_sinc.comp (continuous_const.mul h))).mul ih

theorem continuous_parameter (u : List (SpinTest 2)) (ω : Field 2) :
    Continuous (fun ε => word ε u ω) := by
  induction u with
  | nil => exact continuous_const
  | cons f u ih =>
    exact (continuous_const.mul (continuous_sinc.comp (continuous_id.mul continuous_const))).mul ih

theorem dominates (ε : ℝ) (u : List (SpinTest 2)) (ω : Field 2) :
    |word ε u ω| ≤ |word 0 u ω| := by
  induction u with
  | nil => exact le_rfl
  | cons f u ih =>
    change |sine ε (ω f) * word ε u ω| ≤ |sine 0 (ω f) * word 0 u ω|
    rw [abs_mul, abs_mul, show sine 0 (ω f) = ω f by simp [sine]]
    exact mul_le_mul (sine_le _ _) ih (abs_nonneg _) (abs_nonneg _)

theorem bounded {ε : ℝ} (he : 0 < ε) (u : List (SpinTest 2)) (ω : Field 2) :
    |word ε u ω| ≤ ε⁻¹ ^ u.length := by
  induction u with
  | nil => simp [word]
  | cons f u ih =>
    change |sine ε (ω f) * word ε u ω| ≤ _
    rw [abs_mul, List.length_cons, pow_succ']
    exact mul_le_mul (sine_bound he _) ih (abs_nonneg _) (by positivity)

theorem parity (ε : ℝ) (u : List (SpinTest 2)) (ω : Field 2) :
    word ε u (-ω) = (-1)^u.length * word ε u ω := by
  induction u with
  | nil => simp [word]
  | cons f u ih =>
    change sine ε ((-ω) f) * word ε u (-ω) = _ * (sine ε (ω f) * word ε u ω)
    rw [ih, List.length_cons, pow_succ']
    simp only [sine, neg_apply, mul_neg, sinc_neg]
    ring

/-- Locality holds pointwise and is unchanged by the approximation. -/
theorem congr {u : List (SpinTest 2)} {ω ω' : Field 2} (ε : ℝ)
    (he : ∀ f ∈ u, ω f = ω' f) : word ε u ω = word ε u ω' := by
  unfold word
  exact congrArg List.prod (List.map_congr_left fun f hf => congrArg (sine ε) (he f hf))

theorem append (ε : ℝ) (u v : List (SpinTest 2)) (ω : Field 2) :
    word ε (u ++ v) ω = word ε u ω * word ε v ω := by simp [word]

theorem integrable {μ : FieldLaw 2} (h : IntegrableWords μ) (u : List (SpinTest 2)) :
    Integrable (word 0 u) μ.toMeasure := by
  have he (ω : Field 2) : word 0 u ω = ∏ i : Fin u.length, ω (u.get i) := by
    rw [plain]
    conv_lhs => rw [← List.ofFn_get u]
    rw [List.map_ofFn, List.prod_ofFn]
    rfl
  rw [funext he]
  exact h u.length u.get

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Observation
