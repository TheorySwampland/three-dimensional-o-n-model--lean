module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Change.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Variation.Scale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Absorb the price of every projected layer on one logarithmic cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Change

open Finset Filter Reference MeasureTheory
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Meet.Reading (positive project Hilbert record)
open Meet.Taylor (table)
open Recovery.Letter (Word)
open Chain.Scale.Report (distance distance_nonneg moment_le)
open Chain.Scale.Report.Gain.Interior (sharp sharp_change discarded_moment good discarded)
open Chain.Scale.Report.Gain.Carrier (Decays sharpen sharp_sum word_moment)
open Chain.Scale.Report.Gain.Carrier.Tier (sharpen_decays)
open Chain.Scale.Report.Gain.Carrier.Balance (partialWord partial_expand NormLE layers_tail)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed expand_one)
open Actual.Update (Layers)
open Actual.Reverse (Test normAt normAt_nonneg normAt_power)
open Real (exp)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {F : Layers A} {k J m n a : ℕ} {D C d y r : ℝ}
    (hp : ∀ L x, 0 < entries p L x) (hq : ∀ L x, 0 < entries q L x)

open Meet (PositiveScale depth window)
open Actual.Residual (absorb_nat)
open scoped Topology
variable {I : Type} {l : Filter I} {z : I → ℝ}

theorem polynomial (hz : PositiveScale l z) (L a : ℕ) (hC : 0 ≤ C) :
    ∀ᶠ i in l, C*(1+(depth z L i:ℝ))^a*z i ≤ 1 := by
  let c := exp 1*C*((L:ℝ)+2)^a
  have h := (isLittleO_pow_exp_pos_mul_atTop a one_pos).comp_tendsto hz.window_top
  filter_upwards [(h.const_mul_left c).bound one_pos,hz.pos,hz.large,hz.upper_depth L]
    with i h hp hl hu
  change ‖c*window z i^a‖ ≤ 1*‖exp (1*window z i)‖ at h
  rw [one_mul,one_mul,Real.norm_of_nonneg (Real.exp_pos _).le] at h
  have he : exp 1 * (C*(1+(depth z L i:ℝ))^a) ≤ exp (window z i) := by
    refine le_trans ?_ ((le_abs_self _).trans h)
    unfold c
    rw [← mul_assoc, mul_assoc (exp _ * C),← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by linarith only [hl,hu]) a) (by positivity)
  rw [window,Real.exp_sub,Real.exp_log hp,le_div_iff₀ hp,mul_assoc] at he
  exact le_of_mul_le_mul_left (he.trans_eq (mul_one _).symm) (Real.exp_pos _)

theorem power (hz : PositiveScale l z) (L a m : ℕ) (hC : 0 ≤ C) :
    ∀ᶠ i in l, C*((1+(depth z L i:ℝ))^a*z i)^(m+1) ≤ z i^m := by
  filter_upwards [polynomial hz L (a*(m+1)) hC,hz.pos] with i hi hp
  rw [mul_pow,← pow_mul,pow_succ' (z i),← mul_assoc,← mul_assoc]
  exact mul_le_of_le_one_left (pow_pos hp _).le hi

theorem count (hz : PositiveScale l z) (L a m : ℕ) (hC : 0 ≤ C) :
    ∀ᶠ i in l, ((depth z L i+1:ℕ):ℝ)*C*((1+(depth z L i:ℝ))^a*z i)^(m+1) ≤ z i^m := by
  filter_upwards [polynomial hz L (a*(m+1)+1) hC,hz.pos] with i hi hp
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left (pow_pos hp m).le hi)
  rw [mul_pow,← pow_mul,pow_succ (1+_),pow_succ (z i)]
  push_cast
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Change
end
