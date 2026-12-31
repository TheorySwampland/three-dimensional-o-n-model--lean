module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Frame.Integral.Toll
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A width above the fifth power and a quadratic aspect ratio give a common logarithmic price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Integral

open Real Set Filter MeasureTheory
open Tip (angleOf bend)
open Strong.Hinge (Paid Priced Average zone)
open Latitude (widths)
open scoped Topology NNReal ENNReal

variable {r u v l w L t X A B C h δ : ℝ} {e : Bool}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x : H}

def weight (L : ℝ) := L^2 * log (exp 1 / L)

theorem log_one (hL : L ∈ Ioc (0:ℝ) 1) : 1 ≤ log (exp 1 / L) := by
  rw [log_div (exp_pos _).ne' hL.1.ne',log_exp]
  linarith only [log_nonpos hL.1.le hL.2]

theorem weight_pos (hL : L ∈ Ioc (0:ℝ) 1) : 0 < weight L :=
  mul_pos (sq_pos_of_pos hL.1) (zero_lt_one.trans_le (log_one hL))

theorem log_le (hL : L ∈ Ioc (0:ℝ) 1) (hl : l ∈ Ioc (0:ℝ) 1)
    (hw : L^5 ≤ w) : log (l/w) ≤ 5*log (exp 1 / L) := by
  have hp := pow_pos hL.1 5
  have hb := Real.log_le_log hp hw
  rw [log_pow,Nat.cast_ofNat] at hb
  rw [log_div hl.1.ne' (hp.trans_le hw).ne',log_div (exp_pos _).ne' hL.1.ne',log_exp]
  linarith only [hb,log_nonpos hl.1.le hl.2]

theorem average (h : Priced x M t δ C) (hc : 0 ≤ C) (hL : L ∈ Ioc (0:ℝ) 1)
    (hl : l ∈ Ioc (0:ℝ) 1) (ht : l ≤ t) (hw : L^5 ≤ w) (hd : w ≤ δ*l^2)
    (hb : w ≤ B*L^2*l^2) : Average (Paid x M l w) (5*C*B*weight L) := by
  have hp := (pow_pos hL.1 5).trans_le hw
  refine (h _ ⟨hl.1,ht⟩ _ hp hd).mono ?_
  have ha : w/l^2 ≤ B*L^2 := (div_le_iff₀ (sq_pos_of_pos hl.1)).mpr hb
  have hi := log_le hL hl hw
  have hh := zero_le_one.trans (log_one hL)
  refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hi
    (div_nonneg hp.le (sq_nonneg _))).trans (mul_le_mul_of_nonneg_right ha (by positivity))) hc).trans_eq ?_
  unfold weight
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Integral
end
