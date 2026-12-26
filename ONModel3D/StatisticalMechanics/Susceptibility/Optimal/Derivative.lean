module

public import ONModel3D.StatisticalMechanics.Susceptibility.Optimal.Direction
public import ONModel3D.StatisticalMechanics.Susceptibility.Optimal.Four
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Ratio.Derivative

/-! The derivative along the allowed direction is the negative of the
change in xy-cft/kelvin/bond.md (3). The Fourier derivative incorporates
the change of the partition function. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Optimal

open PhaseDiagram.XY
open QuantumFieldTheory.SpinField.NonGaussian.Bridge
open QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Ratio (fourier_deriv)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
  (g : Graph I E) (q : I → ℝ)

theorem response_deriv (e : E) (x y : I) :
    HasDerivAt (fun t => Real.sqrt (q x) * Real.sqrt (q y) *
      fourier g.charge (weights g (decrease g.coupling (Pi.single e 1) t) q)
        (evaluation x / evaluation y))
      (-variation g q (g.left e) (g.right e) x y) 0 := by
  let d : E → ℝ := Pi.single e (Real.sqrt (q (g.left e)) * Real.sqrt (q (g.right e)))
  have hd := fourier_deriv g.charge (g.weaken q) d (evaluation x / evaluation y) 0
  rw [decrease_zero, Finset.sum_eq_single_of_mem e (Finset.mem_univ e)
    (fun z _ hz => by rw [show d z = 0 from Pi.single_eq_of_ne hz _, zero_mul])] at hd
  simp only [weights_decrease]
  refine (hd.const_mul (Real.sqrt (q x) * Real.sqrt (q y))).congr_deriv ?_
  rw [variation, ← four_average, response, response,
    show g.charge e = evaluation (g.left e) / evaluation (g.right e) from rfl]
  simp only [d, Pi.single_eq_same]
  ring

theorem perturb_deriv (f : I → ℝ) (e : E) :
    HasDerivAt (perturb g q f e) (-Bond.change g q f (g.left e) (g.right e)) 0 := by
  rw [change_eq]
  simp only [← Finset.sum_neg_distrib, ← mul_neg]
  exact HasDerivAt.fun_sum fun x _ =>
    HasDerivAt.fun_sum fun y _ => (response_deriv g q e x y).const_mul (f x * f y)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Optimal
