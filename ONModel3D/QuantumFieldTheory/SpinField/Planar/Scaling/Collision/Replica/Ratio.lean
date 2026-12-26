module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Graph
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Ratio.Covariance
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Mean.Zero

/-! Relative vacuum estimate for two nonnegative vertical perturbations.
Vary one perturbation in the log partition function and the other in
the resulting edge expectation. Each cross term then pays for exactly
two two-point functions of the graph with both perturbations. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica

open NonGaussian.Bridge

variable {I E : Type} [Fintype I] [Fintype E] (g : Graph I E)
    (v w : I → ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w) (B : I → I → ℝ)
    (hB : ∀ i j, w i ≠ 0 → v j ≠ 0 → ∀ a b : Bool,
      response (double g (v+w) (add_nonneg hv hw)) 1 (a,i) (b,j) ≤ B i j)
include hB

namespace Ratio

private theorem slope (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    (∑ i, 2 * w i * link g (v + s • w) i) - (∑ i, 2 * w i * link g (0 + s • w) i) ≤
      4 * ∑ i, ∑ j, w i * v j * B i j ^ 2 := by
  have h₀ : 0 ≤ s • w := smul_nonneg hs.1 hw
  have h₁ : s • w + v ≤ v + w := by
    rw [add_comm]
    exact add_le_add le_rfl (show s • w ≤ w from fun i => mul_le_of_le_one_left (hw i) hs.2)
  rw [← Finset.sum_sub_distrib,Finset.mul_sum,zero_add,add_comm v (s • w)]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases eq_or_ne (w i) 0 with hi|hi
  · simp [hi]
  have h := link_increment g h₀ hv h₁ i (B i) (fun j hj => hB i j hi hj)
  rw [← mul_sub]
  refine (mul_le_mul_of_nonneg_left h (mul_nonneg zero_le_two (hw i))).trans_eq ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem log_mass_sub :
    Real.log (mass g (v+w)) - Real.log (mass g w) - Real.log (mass g v) ≤
      4 * ∑ i, ∑ j, w i * v j * B i j ^ 2 := by
  have h := increment (fun t => (log_mass_deriv g v w t).sub (log_mass_deriv g 0 w t))
    (slope g v w hv hw B hB)
  simpa only [Pi.sub_apply,one_smul,zero_smul,zero_add,add_zero,mass_zero,Real.log_one,
    sub_zero] using h

end Ratio

/-- Vacuum comparison with the factor four from the two orientations of
each vertical edge. The bound on cross responses is needed only between
the supports of w and v. -/
theorem mass_add_le :
    mass g (v+w) ≤ Real.exp (4 * ∑ i, ∑ j, w i * v j * B i j ^ 2) * mass g v * mass g w := by
  have hp := mass_pos g v
  have hq := mass_pos g w
  rw [← Real.log_le_log_iff (mass_pos g _) (by positivity),Real.log_mul (by positivity) hq.ne',
    Real.log_mul (Real.exp_pos _).ne' hp.ne',Real.log_exp]
  linarith only [Ratio.log_mass_sub g v w hv hw B hB]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica
