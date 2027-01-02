module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Cut
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Every tested upper radius eventually lies inside the live range and is separated from the starting radius by a positive fraction of the requested depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Band

open Filter Finset Network Critical
open Real (exp)
open scoped Classical Topology

variable {κ : Type} {F : Flow.Frame κ}
    {K j k h i n : ℕ} {a δ P C : ℝ}

def span (F : Flow.Frame κ) := ((4:ℝ)*F.long)⁻¹

theorem span_pos (F : Flow.Frame κ) : 0 < span F :=
  inv_pos.mpr (mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero F.long_pos)))

theorem wide (F : Flow.Frame κ) (K : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ i : ℕ, 2*i ≤ j →
      F.ratio.val * (j:ℝ)^K < (Axis.scale F i j).val := by
  have hp := tendsto_pow_const_div_const_pow_of_one_lt (K*2) F.period_gt
  filter_upwards [(hp.const_mul (F.ratio.val^2)).eventually_lt_const (by simp :
    F.ratio.val^2*0 < 1)] with j hj i hi
  rw [← mul_div_assoc,div_lt_iff₀ (pow_pos F.period_pos _),one_mul,pow_mul,← mul_pow] at hj
  have hu : F.period^j ≤ (Axis.scale F i j).val^2 := by
    rw [scale_div,div_pow,le_div_iff₀ (pow_pos (pow_pos F.period_pos _) _),sq (F.period^j)]
    exact mul_le_mul_of_nonneg_left
      ((pow_mul F.period i 2).symm.trans_le
        (pow_le_pow_right₀ F.period_gt.le (by rwa [Nat.mul_comm]))) (pow_pos F.period_pos _).le
  exact lt_of_pow_lt_pow_left₀ 2 (Axis.scale F i j).property.le (hj.trans_le hu)

theorem inside (F : Flow.Frame κ) (K : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ i : ℕ, 4*i ≤ j →
      Live F K j i ∧ ∀ n, Cut F K j i n → span F*j ≤ n := by
  filter_upwards [wide F K] with j hj i hi
  have hb : 1 ≤ F.ratio.val := one_le_pow₀ F.period_gt.le
  refine ⟨⟨by omega,(le_mul_of_one_le_left (by positivity) hb).trans
    (hj i (by omega)).le⟩,?_⟩
  intro n hn
  have hu : ¬2*(i+n*F.long) ≤ j := fun h => (hj _ h).not_ge hn.stop.le
  have h₁ : j ≤ 4*(n*F.long) := by omega
  rw [span,inv_mul_le_iff₀ (mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero F.long_pos))),
    mul_assoc,mul_comm (F.long:ℝ)]
  exact_mod_cast h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Band
end
