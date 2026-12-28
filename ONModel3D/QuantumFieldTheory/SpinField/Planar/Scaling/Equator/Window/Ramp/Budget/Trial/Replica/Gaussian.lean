module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica.Gaussian.Score

/-! Exact finite-replica moment of the white Gaussian sheet. Collecting
the signals before integration cancels the individual square terms and
leaves only the interaction between distinct replicas. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica

open MeasureTheory Finset Magnetic

variable (X : ℝ) (D : Finset White.Tag) {k : ℕ} (ω : Fin k → Channel.Field)

theorem gaussian_moment :
    (∫ z, ∏ i, Joint.gaussian X D z (ω i) ∂White.noise) =
      ∏ j ∈ D, Real.exp (∑ l : Fin 2,
        (((∑ i, White.signal X j (ω i) l) ^ 2 - ∑ i, White.signal X j (ω i) l ^ 2) / 2)) := by
  have he (z : White.Tag → Channel.Vector) :
      (∏ i, Joint.gaussian X D z (ω i)) =
        (∏ j ∈ D, Real.exp (∑ l : Fin 2,
          (((∑ i, White.signal X j (ω i) l) ^ 2 - ∑ i, White.signal X j (ω i) l ^ 2) / 2))) *
          Real.exp (∑ j ∈ D, White.score (∑ i, White.signal X j (ω i)) (z j)) := by
    simp only [Joint.gaussian, White.entry, ← Real.exp_sum, ← Real.exp_add]
    rw [sum_comm, ← sum_add_distrib]
    exact congrArg Real.exp (sum_congr rfl fun j _ =>
      score_sum (fun i => White.signal X j (ω i)) (z j))
  simp only [he, integral_const_mul, score_noise, mul_one]

theorem gaussian_integrable :
    Integrable (fun z => ∏ i, Joint.gaussian X D z (ω i)) White.noise := by
  apply Integrable.of_integral_ne_zero
  rw [gaussian_moment]
  exact (prod_pos fun _ _ => Real.exp_pos _).ne'

theorem continuous_gaussian_moment (k : ℕ) :
    Continuous (fun ω : Fin k → Channel.Field =>
      ∏ j ∈ D, Real.exp (∑ l : Fin 2,
        (((∑ i, White.signal X j (ω i) l) ^ 2 - ∑ i, White.signal X j (ω i) l ^ 2) / 2))) := by
  refine continuous_finsetProd _ fun j _ => Continuous.rexp (continuous_finsetSum _ fun l _ => ?_)
  have hs (i : Fin k) : Continuous (fun ω : Fin k → Channel.Field => White.signal X j (ω i) l) :=
    (continuous_apply l).comp ((White.continuous_signal X j).comp (continuous_apply i))
  exact (((continuous_finsetSum _ fun i _ => hs i).pow 2).sub
    (continuous_finsetSum _ fun i _ => (hs i).pow 2)).div_const 2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica
