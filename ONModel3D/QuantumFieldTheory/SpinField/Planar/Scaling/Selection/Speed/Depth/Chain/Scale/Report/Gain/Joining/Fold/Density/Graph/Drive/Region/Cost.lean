module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Drive.Region.Hole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Report
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! First choose an exclusion exponent from the number of possible labels and the price of the reading. Every later list of centers then has the prescribed total error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Drive.Region

open Filter MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point radius)
open scoped Classical Topology

open Meet (PositiveScale window)
open Real (exp log)
open Volume (unitVolume unitVolume_pos)

variable {l : Filter ℕ} {w : ℕ → ℝ}
    {A B E W t n : ℝ} {k : ℕ}

theorem price (ht : 0 < t) (hw : 1 - log t = W)
    (hW : 0 ≤ W) (hu : unitVolume ≤ exp W)
    (he : A + B + k + 1 ≤ 3*E) :
    exp (A*W) * exp (-E*W)^3 * unitVolume * exp (B*W) ≤ t^k := by
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by positivity))
    (Real.exp_pos _).le).trans ?_
  conv_rhs => rw [← Real.exp_log ht,← Real.exp_natCast_mul]
  rw [← Real.exp_natCast_mul,← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  push_cast
  have h₁ := mul_le_mul_of_nonneg_right he hW
  have h₂ : log t = 1 - W := by linarith only [hw]
  rw [h₂]
  linarith only [h₁,Nat.cast_nonneg (α := ℝ) k]

theorem paid (hw : PositiveScale l w) (A B : ℝ) (k : ℕ) :
    ∀ᶠ E : ℝ in atTop, ∀ᶠ s in l, ∀ {ι : Type} (S : Finset ι) (z : ι → Point 2) (D : Set (Point 2))
      (f : Point 2 → ℝ), (S.card:ℝ) ≤ exp (A*window w s) →
      MeasurableSet D → IntegrableOn f D →
      (∀ x ∈ D \ clear D S z (exp (-E*window w s)), |f x| ≤ exp (B*window w s)) →
      |(∫ x in D, f x) - ∫ x in clear D S z (exp (-E*window w s)), f x| ≤ w s^k := by
  filter_upwards [eventually_ge_atTop ((A+B+k+1)/3)] with E he
  filter_upwards [hw.pos,hw.large,hw.window_top.eventually_ge_atTop (log unitVolume)]
    with s hs hW hu ι S z D f hc hD hf h
  have hv := unitVolume_pos
  refine (omitted hD hf (Real.exp_pos _).le (Real.exp_pos _).le h).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (by positivity)) hv.le) (Real.exp_pos _).le).trans ?_
  exact price hs rfl (zero_le_one.trans hW) ((Real.log_le_iff_le_exp hv).mp hu)
    (by linarith only [he])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Drive.Region
end
