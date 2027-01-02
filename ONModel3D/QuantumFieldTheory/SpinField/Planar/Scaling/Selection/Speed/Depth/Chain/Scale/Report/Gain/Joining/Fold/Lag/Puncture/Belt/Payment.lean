module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Belt.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Read.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Transfer.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pay the pointwise residual by the number of sites and the inverse-cube term by the number of shells. The terminal precision only needs the exponential box budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Belt

open Critical Finset WordJet Real Filter
open Meet (depth window PositiveScale)
open Density.Transfer (extent)
open scoped Topology

variable {L D j n M k : ℕ} {W : ℝ} {S : Finset Site}

def cost (M L : ℕ) (W : ℝ) (j : ℕ) :=
  (343*((L:ℝ)*j+1)+27)*exp (-((M:ℝ)+3)*W)

theorem cost_nonneg (M L : ℕ) (W : ℝ) (j : ℕ) : 0 ≤ cost M L W j := by
  unfold cost
  positivity

theorem pay (hn : (n:ℝ) ≤ exp (L*(j:ℝ))) (hS : S ⊆ box n)
    (hj : ((M:ℝ)+3)*W ≤ j) (f : Site → Direction)
    (hf : ∀ v ∈ S, testNorm k 1 (f v) ≤
      exp (-((M:ℝ)+3)*W)*weight v + exp (-((3*L+1:ℕ):ℝ)*j)) :
    testNorm k 1 (∑ v ∈ S, f v) ≤ cost M L W j := by
  refine (map_sum_le_sum ..).trans ((sum_le_sum hf).trans ?_)
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,cost,add_mul]
  refine add_le_add ?_ ?_
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (count hn hS) (exp_pos _).le
  refine (mul_le_mul_of_nonneg_right (cells hn hS) (exp_pos _).le).trans ?_
  rw [mul_assoc,← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  push_cast
  linarith only [hj]

theorem extent_bound (hj : 1 ≤ j) (hn : n ≤ extent L j) :
    (n:ℝ) ≤ exp ((L+1:ℕ)*(j:ℝ)) := by
  have he : 1 ≤ exp (L*(j:ℝ)) := one_le_exp (by positivity)
  have h₂ : 2 ≤ exp (j:ℝ) := by
    linarith only [add_one_le_exp (j:ℝ),show (1:ℝ) ≤ j from Nat.one_le_cast.mpr hj]
  refine (Nat.cast_le.mpr hn).trans ((Nat.ceil_lt_add_one (exp_pos _).le).le.trans ?_)
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,exp_add]
  exact (show exp (L*(j:ℝ))+1 ≤ exp (L*(j:ℝ))*2 by linarith only [he]).trans
    (mul_le_mul_of_nonneg_left h₂ (exp_pos _).le)

theorem afford {l : Filter ℕ} {w : ℕ → ℝ} (hw : PositiveScale l w) (M L D : ℕ) :
    ∀ᶠ s in l,
      let j := depth w D s
      (1+2*(j:ℝ))*cost M L (window w s) j ≤ w s^M := by
  let A := 1+2*((D:ℝ)+1)
  let B := 343*((L:ℝ)*((D:ℝ)+1)+1)+27
  have he := (tendsto_exp_atTop.comp hw.window_top).eventually_ge_atTop (A*B)
  filter_upwards [he,hw.pos,hw.large,hw.upper_depth D] with s hs hp hn hu j
  have ht : window w s ≤ exp (window w s) :=
    (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  have h₁ : 1+2*(j:ℝ) ≤ A*window w s := by unfold A; linarith only [hu,hn]
  have h₂ : 343*((L:ℝ)*j+1)+27 ≤ B*window w s := by
    unfold B
    linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) L),hn]
  have h₃ := mul_le_mul h₁ h₂ (by positivity) ((by positivity : 0 ≤ 1+2*(j:ℝ)).trans h₁)
  rw [mul_mul_mul_comm] at h₃
  have h₄ := h₃.trans (mul_le_mul hs (mul_self_le_mul_self (zero_le_one.trans hn) ht)
    (mul_self_nonneg _) (exp_pos _).le)
  change _ ≤ exp (window w s) * (exp (window w s)*exp (window w s)) at h₄
  rw [cost,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right h₄ (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add,← exp_add,
    show w s^M = exp (M*log (w s)) by rw [exp_natCast_mul,exp_log hp],exp_le_exp]
  unfold window
  linarith only [Nat.cast_nonneg (α := ℝ) M]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Belt
end
