module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Amplify

/-! At the positive layers the one-step cutoff has already passed. The surviving continuation is exactly the empty continuation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal


open Finset Filter Shield.Frontier.Letter
open Real (exp log)
open Attach (Layers sumRate)
open Joining.Precision.Partition (next count_next added_next)
open scoped Classical Topology

variable {I X : Type} {S V : Finset I} {G : Mesh X} {U Y : I → Finset X}
    {w : I → ℂ} {f g : Finset I → ℂ} {d : I → ℕ} {n L j k : ℕ}
    {B y u : ℝ} {R : Register X} {x z : ℂ}

theorem paid_tail (h : Layers 1 n L B (log y) u j R x z)
    (hj : 1 ≤ j) (hu : 0 ≤ u) (hy : 1 ≤ y)
    (ht : sumRate L (y*u) j n ≤ 1) (hk : R.count n j ≤ k) :
    Paid B y k (sumRate L (y*u) j n) x z := by
  induction h generalizing k with
  | done hx hz =>
    simp only [sumRate,Ico_self,sum_empty]
    rw [Nat.cast_one,mul_one,Real.exp_log (zero_lt_one.trans_le hy)] at hz
    exact .terminal hx hz
  | @step j R G I S U Y w d f g h₀ hL hm ha hb _ ih =>
    rw [Attach.retained,Attach.keep,ite_eq_right (show ¬ j ≤ 1/4 by omega),← erased]
    refine paid_step h₀ hL hu hy ht hk hm ha hb (Attach.collect G S U _ w f) ?_
    exact fun V hv hv' _ ht' hk' => ih V hv hv' (Nat.succ_pos _) ht' hk'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
