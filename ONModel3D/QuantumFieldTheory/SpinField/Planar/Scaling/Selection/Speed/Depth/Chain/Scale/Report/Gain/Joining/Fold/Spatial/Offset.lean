module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Spatial.Subinterval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Spatial.Bill
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Start one place beyond the center inside a slightly wider symmetric interval.
The extra displacement costs at most one fixed growth factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Spatial

open Real

variable {R : ℕ → ℕ} {s z t : ℕ}

theorem offset_pair (h : z+t ≤ R s) :
    start R (Nat.pair s (z+t)) + (z+t+z) = R s+z := by
  rw [start,span_pair h,sample_pair]
  omega

theorem offset_add (h : z+t ≤ R s) (i : ℕ) :
    start R (Nat.pair s (z+t)) + (z+t+z+i) = R s+z+i := by
  rw [← Nat.add_assoc,offset_pair h]

theorem offset_bill {C H γ : ℝ} (hC : 1 ≤ C) (hH : 0 ≤ H) (hγ : 0 < γ)
    (hz : z ≤ 1) (t a M : ℕ) :
    bill C a γ (z+t) M * H ≤ C*exp γ*(1+M)^a*H*exp (γ*t) := by
  have hc := zero_le_one.trans hC
  have ht : exp (γ*(↑(z+t):ℝ)) ≤ exp γ * exp (γ*t) := by
    rw [← exp_add,Nat.cast_add,mul_add]
    exact exp_le_exp.mpr (add_le_add
      (mul_le_of_le_one_right hγ.le (by exact_mod_cast hz)) le_rfl)
  unfold bill
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity)) hH).trans_eq
    (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Spatial
end
