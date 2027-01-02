module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Gap.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Radius
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Restore the original test radius once. The extra annulus leaves a strict gain after paying for all coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Gap

open Real Finset WordJet TreeJet
open scoped Classical Topology

variable {M D θ K η E W r : ℝ} {k i : ℕ}

theorem recover (ht : 0 ≤ θ) (hu : θ ≤ 1) (k : ℕ) (r : ℝ) (v : Direction) :
    θ^k * testNorm k r v ≤ testNorm k (θ*r) v := by
  simp only [testNorm,radius_eq,mul_sum,abs_mul,abs_of_nonneg ht,mul_pow]
  refine sum_le_sum fun i hi => ?_
  rw [mul_left_comm (θ^k)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht hu
      (Nat.le_of_lt_succ (mem_range.mp hi))) (by positivity)) (apply_nonneg ..)

variable {I : Type} [Fintype I] {F : Scalar.Charge I} {f : I → Direction} {B τ : ℝ}

theorem recover_mass (ht : 0 < θ) (hu : θ ≤ 1) (hb : 0 ≤ B)
    (he : η*K ≤ θ^k*τ)
    (hf : F.mass k (θ*r) f ≤ B^(k+1) * (θ^(k+1)*W + η*K)) :
    F.mass k r f ≤ B^(k+1) * (θ*W+τ) := by
  apply le_of_mul_le_mul_left _ (pow_pos ht k)
  refine le_trans ?_ (hf.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl he)
    (pow_nonneg hb _)).trans_eq ?_))
  · simp only [Scalar.Charge.mass,Scalar.Charge.mean,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (recover ht.le hu _ _ _) (F.positive _)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Gap
end
