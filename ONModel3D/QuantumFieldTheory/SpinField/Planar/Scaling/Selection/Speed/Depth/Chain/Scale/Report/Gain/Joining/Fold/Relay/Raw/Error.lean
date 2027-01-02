module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Production.Demand
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Extract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Truncate.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Sweep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Keep the coefficient cost of restoring the original column separate from the error in the terminal predictions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Raw

open Filter Finset WordJet PowerSeries TreeJet
open Real (exp log)
open scoped Classical Topology

variable {Ω κ : Type} [Fintype Ω] [Fintype κ]
    {S : System Ω κ} {k i j l : ℕ}
    {F X O Y : Ω → Direction} {D E H M P ε δ Z L B R : ℝ}

omit [Fintype κ] in
theorem reading (S : System Ω κ) (B R : ℝ) (i : ℕ) (hε : 0 < ε)
    (hf : testNorm k 1 (S.law.law (O*F) - S.law.law (O*X)) ≤ E)
    (hy : testNorm k (Arm.test ε k j) (S.law.law (O*X) - S.law.law (Y*X)) ≤ D) :
    ∀ o ≤ k, |coeff o (Lag.observed S B R O F i) - coeff o (Lag.observed S B R Y X i)| ≤
      |volume B R i| * (exp (ε*j)*(E+D)) := by
  intro o ho
  rw [Lag.observed,Lag.observed,← map_sub,← mul_sub,coeff_C_mul,abs_mul]
  refine mul_le_mul_of_nonneg_left ((Relay.extract hε k j ho _).trans ?_) (abs_nonneg _)
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [← sub_add_sub_cancel _ (S.law.law (O*X))]
  exact (map_add_le_add ..).trans (add_le_add
    ((norm_scale (Real.exp_pos _).le (TreeJet.test_le hε k j) _ _).trans hf) hy)

theorem error_rate (L ε P W : ℝ) :
    ∀ᶠ j : ℕ in atTop,
      exp (L*j)*(exp (ε*j)*(exp (-(L+ε+P+1)*j) + W*exp (-(L+ε+P+1)*j))) ≤
        exp (-P*j) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1+W)]
    with j hj
  have hu := hj.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  rw [← one_add_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le) (Real.exp_pos _).le)
      (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Raw
end
