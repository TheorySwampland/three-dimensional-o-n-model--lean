module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Fee
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Pay for all exponential losses along a linearly bounded number of reports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Clock

open Finset PowerSeries WordJet TreeJet
open Network Critical NonGaussian MeasureTheory
open Network.Flow.Mark (Book)
open scoped Classical

open Real (exp log)

variable {κ : Type} [Fintype κ] {b : Book κ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {D A₀ C₀ q : ℝ}
    {a : Arm.Rate} {u : Setting ν b D A₀ C₀ q a}
    {L j n k : ℕ} {M B H c A E K R σ : ℝ}

def overhead (L : ℕ) (B A E : ℝ) := |A|+|E|+(1+B)*L

theorem flat (hB : 1 ≤ B) (hn : n ≤ L*j) (hj : 1 ≤ j)
    (hc : M + overhead L B A E ≤ c) :
    exp (-c*j)*B^n*(A+n*E) ≤ exp (-M*j) := by
  have hb := zero_le_one.trans hB
  have hp : B^n ≤ exp ((n:ℝ)*B) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ hb
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) _
  have ha : A+n*E ≤ exp (|A|+|E|)*exp n := by
    have hu : |A|+|E| ≤ exp (|A|+|E|) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    refine le_trans ?_ (mul_le_mul hu (Real.add_one_le_exp _) (by positivity) (Real.exp_pos _).le)
    linarith only [le_abs_self A,abs_nonneg E,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (abs_nonneg A),
      mul_le_mul_of_nonneg_left (le_abs_self E) (Nat.cast_nonneg (α := ℝ) n)]
  have he := (mul_le_mul_of_nonneg_left ha
    (mul_nonneg (Real.exp_pos (-c*j)).le (pow_nonneg hb _))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (Real.exp_pos (-c*j)).le)
      (by positivity))
  refine he.trans ?_
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have hn' : (n:ℝ) ≤ (L:ℝ)*j := by exact_mod_cast hn
  unfold overhead at hc
  linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) j),
    mul_le_mul_of_nonneg_left hn' (by positivity : 0 ≤ 1+B),
    le_mul_of_one_le_right (show 0 ≤ |A|+|E| by positivity) (Nat.one_le_cast.mpr hj : 1 ≤ (j:ℝ))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Clock
end
