module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Reduce
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Geometric decay absorbs any prescribed power of the speed outside a sufficiently large multiple of the logarithmic window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior

open Filter Real Meet
open scoped Topology

variable {l : Filter ℕ} {w : ℕ → ℝ} {b C : ℝ}

theorem cutoff (hw : PositiveScale l w) (hb : b ∈ Set.Ioo (0:ℝ) 1)
    (hC : 0 ≤ C) (M : ℕ) :
    ∀ᶠ B : ℝ in atTop, ∀ᶠ s in l, ∀ j : ℕ, B * window w s ≤ j →
      C * b^j ≤ w s ^ M := by
  have hn := Real.log_neg hb.1 hb.2
  have hz : 0 < -log b := neg_pos.mpr hn
  have he := hw.zero.const_mul C
  rw [mul_zero] at he
  filter_upwards [eventually_ge_atTop ((M+1:ℝ)/(-log b))] with B hB
  filter_upwards [hw.pos,hw.large,he.eventually_le_const zero_lt_one] with s hs hu hC' j hj
  have hl : (j:ℝ) * log b ≤ ((M+1:ℕ):ℝ) * log (w s) := by
    have h₁ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hz).mp hB) (zero_le_one.trans hu)
    have h₂ := mul_le_mul_of_nonneg_right hj hz.le
    unfold window at h₁ h₂
    push_cast
    linarith only [h₁,h₂,Nat.cast_nonneg (α := ℝ) M]
  have hp := Real.exp_le_exp.mpr hl
  rw [Real.exp_natCast_mul,Real.exp_natCast_mul,Real.exp_log hb.1,Real.exp_log hs] at hp
  refine (mul_le_mul_of_nonneg_left hp hC).trans ?_
  rw [pow_succ',← mul_assoc]
  exact mul_le_of_le_one_left (pow_pos hs _).le hC'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior
end
