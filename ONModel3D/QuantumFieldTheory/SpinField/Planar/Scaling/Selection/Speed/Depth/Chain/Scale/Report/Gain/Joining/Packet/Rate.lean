module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Convolution
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Sum the independent geometric rates of annular decay and private-kernel decay with a strict loss uniform over all rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet

theorem convolution {r R θ : ℝ} (hθ : 0 ≤ θ) (hr : 0 ≤ r) (hR : max θ r < R) :
    ∀ n : ℕ, ∑ j ∈ Finset.range n, θ^(n-1-j) * r^j ≤ 1/(R-θ) * R^n := by
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hR
  let C := 1/(R-θ)
  have hc : 0 < C := one_div_pos.mpr (sub_pos.mpr ha)
  have he : C * (R-θ) = 1 := div_mul_cancel₀ _ (sub_pos.mpr ha).ne'
  intro n
  change _ ≤ C * R^n
  induction n with
  | zero => simpa using hc.le
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.succ_sub_one,Nat.sub_self,pow_zero,one_mul]
    have hs : ∑ j ∈ Finset.range n, θ^(n-j) * r^j =
        θ * ∑ j ∈ Finset.range n, θ^(n-1-j) * r^j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      rw [show n-j = n-1-j+1 by omega,pow_succ',mul_assoc]
    rw [hs]
    refine (add_le_add (mul_le_mul_of_nonneg_left ih (hθ))
      (pow_le_pow_left₀ hr hb.le n)).trans_eq ?_
    rw [pow_succ]
    linarith only [congrArg (fun z => z * R^n) he]


theorem within_rate {r R θ : ℝ} (hθ : 0 ≤ θ) (hr : 0 ≤ r) (hR : max θ r < R) (n : ℕ) :
    θ^n + ∑ j ∈ Finset.range n, θ^(n-1-j) * r^j ≤ (1+1/(R-θ)) * R^n := by
  rw [add_mul,one_mul]
  exact add_le_add (pow_le_pow_left₀ hθ (max_lt_iff.mp hR).1.le n) (convolution hθ hr hR n)

theorem exp_pow (d : ℝ) (n : ℕ) : Real.exp (-(d*n)) = Real.exp (-d)^n := by
  rw [← Real.exp_natCast_mul]
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet
end
