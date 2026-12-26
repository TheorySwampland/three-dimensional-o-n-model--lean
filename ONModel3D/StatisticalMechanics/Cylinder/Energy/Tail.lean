module

public import ONModel3D.StatisticalMechanics.Cylinder.Energy.Heat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A uniform bound for truncations of the occupation series. We use
half of the heat exponent to pay for the omitted frequencies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Energy

open Filter Real
open scoped Topology

variable {N : ℕ+}

def half (N : ℕ+) (a : Occupation) :=
  envelope N.val a * Real.exp (-(1 / 2) * frequency a)

theorem half_summable (N : ℕ+) : Summable (half N) :=
  summable_real _ (by norm_num : (0:ℝ) < 1/2)

theorem half_nonneg (N : ℕ+) (a : Occupation) : 0 ≤ half N a :=
  mul_nonneg (envelope_nonneg _ _) (Real.exp_pos _).le

def tail (N : ℕ+) (B : ℝ) := Real.exp (-(B/2)) * ∑' a, half N a

theorem tail_zero (N : ℕ+) : Tendsto (tail N) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2)))
  unfold tail
  simpa only [Function.comp_apply, id_eq, zero_mul] using h.mul_const (∑' a, half N a)

theorem majorant_half (N : ℕ+) {B : ℝ} {a : Occupation} (ha : B ≤ frequency a) :
    majorant N a ≤ Real.exp (-(B / 2)) * half N a := by
  unfold majorant half
  rw [mul_left_comm (Real.exp _), ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [ha]))
    (envelope_nonneg _ _)

theorem tsum_tail {E : Type*} [NormedAddCommGroup E] {f : Occupation → E}
    (hf : ∀ a, ‖f a‖ ≤ majorant N a) {B : ℝ}
    (h : ∀ a, frequency a < B → f a = 0) : ‖∑' a, f a‖ ≤ tail N B := by
  have hs := (majorant_summable N).of_nonneg_of_le (fun _ => norm_nonneg _) hf
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  rw [tail, ← tsum_mul_left]
  refine hs.tsum_le_tsum (fun a => ?_) ((half_summable N).mul_left _)
  rcases lt_or_ge (frequency a) B with ha | ha
  · rw [h a ha, norm_zero]
    exact mul_nonneg (Real.exp_pos _).le (half_nonneg _ _)
  exact (hf a).trans (majorant_half _ ha)

theorem alias_zero (N : ℕ+) :
    Tendsto (fun L : ℕ+ => tail N (π * L.val)) atTop (𝓝 0) :=
  (tail_zero N).comp
    ((tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop).const_mul_atTop pi_pos)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Energy
end
