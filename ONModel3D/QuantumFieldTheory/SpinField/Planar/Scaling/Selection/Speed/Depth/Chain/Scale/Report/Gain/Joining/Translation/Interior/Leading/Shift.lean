module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Initial.Graph
import Mathlib.Tactic.Positivity

/-! Remove the support degree before evaluating the ordinary graph. The reverse coefficients may depend on the real sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Leading

open Finset Filter Metric
open scoped Classical Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {x : ℕ → E} {C H s t : ℝ} {m : ℕ}

set_option maxHeartbeats 800000

def peel (x : ℕ → E) (m : ℕ) (t : ℝ) := ∑' j, t^j • x (m+j)

variable (hc : 0 ≤ C) (hh : 0 ≤ H) (hx : ∀ j, ‖x j‖ ≤ C * H^j)
    (ht : H * |t| ≤ 1/2)

include hc hh hx ht

theorem summable (m : ℕ) :
    Summable (fun j => t^j • x (m+j)) ∧ ‖peel x m t‖ ≤ C * H^m * 2 := by
  have h (j : ℕ) : ‖t^j • x (m+j)‖ ≤ C * H^m * (1/2)^j := by
    rw [norm_smul,norm_pow,Real.norm_eq_abs,mul_comm]
    refine (mul_le_mul_of_nonneg_right (hx _) (pow_nonneg (abs_nonneg _) _)).trans ?_
    rw [pow_add,← mul_assoc, mul_assoc (C * H^m),← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht _) (by positivity)
  have hs := hasSum_geometric_two.mul_left (C * H^m)
  have hp := Summable.of_norm_bounded hs.summable h
  exact ⟨hp,hp.hasSum.norm_le_of_bounded hs h⟩

theorem first (m : ℕ) : peel x m t = x m + t • peel x (m+1) t := by
  rw [peel,peel,← ((summable hc hh hx ht (m+1)).1.hasSum.const_smul t).tsum_eq]
  refine (summable hc hh hx ht m).1.tsum_eq_zero_add.trans ?_
  congr 1
  · rw [pow_zero,one_smul,add_zero]
  exact tsum_congr fun j => by rw [pow_succ',smul_smul,Nat.add_assoc,Nat.add_comm j]

theorem original (hm : ∀ j < m, x j = 0) :
    ∑' j, t^j • x j = t^m • peel x m t := by
  have hs : Summable (fun j => t^j • x j) := by
    simpa only [zero_add] using (summable hc hh hx ht 0).1
  rw [← hs.sum_add_tsum_nat_add m,peel,← ((summable hc hh hx ht m).1.hasSum.const_smul (t^m)).tsum_eq]
  rw [sum_eq_zero (fun j hj => by rw [hm _ (mem_range.mp hj),smul_zero]),zero_add]
  refine tsum_congr fun j => ?_
  rw [Nat.add_comm j m,pow_add,smul_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Leading
end
