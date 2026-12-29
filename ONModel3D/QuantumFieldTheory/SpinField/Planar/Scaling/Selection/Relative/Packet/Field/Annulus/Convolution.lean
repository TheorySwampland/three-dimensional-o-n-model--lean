module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A strict margin above both geometric ratios bounds their discrete convolution, including equal ratios. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus

theorem convolution {r R : ℝ} (hr : 0 ≤ r) (hR : max (3/4:ℝ) r < R) :
    ∃ C ≥ (0:ℝ), ∀ n : ℕ, ∑ j ∈ Finset.range n, (3/4:ℝ)^(n-1-j) * r^j ≤ C * R^n := by
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hR
  let C := 1/(R-3/4)
  have hc : 0 < C := one_div_pos.mpr (sub_pos.mpr ha)
  have he : C * (R-3/4) = 1 := div_mul_cancel₀ _ (sub_pos.mpr ha).ne'
  refine ⟨C,hc.le,fun n => ?_⟩
  induction n with
  | zero => simpa using hc.le
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.succ_sub_one,Nat.sub_self,pow_zero,one_mul]
    have hs : ∑ j ∈ Finset.range n, (3/4:ℝ)^(n-j) * r^j =
        3/4 * ∑ j ∈ Finset.range n, (3/4:ℝ)^(n-1-j) * r^j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      rw [show n-j = n-1-j+1 by omega,pow_succ',mul_assoc]
    rw [hs]
    refine (add_le_add (mul_le_mul_of_nonneg_left ih (by norm_num))
      (pow_le_pow_left₀ hr hb.le n)).trans_eq ?_
    rw [pow_succ]
    linarith only [congrArg (fun z => z * R^n) he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus
end
