module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Reflection.Cut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A spatial cutoff at depth squared in units of the intermediate
cell size pays for both choices of microscopic cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Reflection

open Filter Real
open scoped Topology

private theorem decay {A τ : ℝ} (hA : 0 < A) (ht : 0 < τ) :
    Tendsto (fun n : ℕ => (A ^ n) ^ 2 * exp (-τ * (n:ℝ)^2)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)
    (.of_forall fun n => mul_nonneg (sq_nonneg _) (exp_pos _).le) ?_
  have he : ∀ᶠ n : ℕ in atTop, 1 + 2 * log A ≤ τ * (n:ℝ) :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop ht).eventually
      (eventually_ge_atTop _)
  filter_upwards [he] with n hn
  have ha : A ^ n = exp ((n:ℝ) * log A) := by rw [exp_natCast_mul, exp_log hA]
  rw [ha, sq, ← exp_add, ← exp_add, Function.comp_apply, exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

variable {Ω : ℕ → Type*} [∀ n, TopologicalSpace (Ω n)] [∀ n, MeasurableSpace (Ω n)]
    [∀ n, CompactSpace (Ω n)] [∀ n, OpensMeasurableSpace (Ω n)]
    {T : ∀ n, Tilt (Ω n)} {p : Seminorm ℝ (SpinTest 2)} {M : SpinTest 2 → ℝ}

theorem close_of_tail (P : ∀ n, Cut (T n)) (L : Tilt.Calibration T p M)
    {A τ : ℝ} (hA : 0 ≤ A) (ht : 0 < τ)
    (he : ∀ᶠ n in atTop, ∀ f, p f ≤ 1 → ∀ x i j, ¬ (P n).keep i j →
      |(P n).piece i j x f| ≤ A * exp (-τ * (n:ℝ)^2)) :
    Close T (fun n => (P n).trial) p
      (fun n => 2 * ((T n).size : ℝ) ^ 2 * (A * exp (-τ * (n:ℝ)^2))) := by
  refine close_of_cut P (.of_forall fun _ => mul_nonneg hA (exp_pos _).le) L.weight he ?_
  have hd := (decay (pow_pos (zero_lt_one.trans L.scale) 3) ht).const_mul (L.C ^ 2 * A)
  rw [mul_zero] at hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
    (.of_forall fun _ => by positivity) ?_
  filter_upwards [L.count] with n hn
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2)
    (mul_nonneg hA (exp_pos _).le)).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Reflection
