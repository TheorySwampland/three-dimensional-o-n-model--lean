module

public import ONModel3D.StatisticalMechanics.Cylinder.Posterior.Laplace

/-! An overlap failure is controlled by two exponential moments of a single replica. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior

open PhaseDiagram
open Stiffness.Frozen (Wiring signAt sign_mono Associated average centered
  average_mul average_mono average_nonneg average_const average_sq_le)
open Real (exp)

variable {V : Type} [Fintype V] {p : V → ℝ}
    {T : Type} {U : Finset T} {X : T → V → ℝ} {t m : ℝ}

theorem mismatch_bound [Preorder V] (hp : Associated p) (ht : 0 ≤ t)
    (hm : m ∈ Set.Icc (0:ℝ) 1) (hX : ∀ x, Monotone (X x))
    (hb : ∀ x a, |X x a| ≤ 1) (hU : U.Nonempty) :
    (∑ a, ∑ b, (if (∑ x ∈ U, X x a * X x b) ≤ 0 then (1:ℝ) else 0) * (p a * p b)) ≤
      exp (-(t * (U.card * (m/2)^2))) *
        (laplace p X U m (4*t) + laplace p X U m (-(4*t))) := by
  rcases le_total (U.card * (m/2)) (∑ i ∈ U, average p (X i)) with h|h
  · exact (hp.mismatch_le hX hb ht (div_nonneg hm.1 zero_le_two) hU h).trans
      (mul_le_mul_of_nonneg_left (laplace_pair hp.nonneg hp.total U m t) (Real.exp_pos _).le)
  refine le_trans ?_ ((laplace_low hp ht hm h).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (laplace_pos hp.nonneg)) (Real.exp_pos _).le))
  refine (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ =>
    mul_le_of_le_one_left (mul_nonneg (hp.nonneg b) (hp.nonneg c)) ?_).trans_eq ?_
  · split <;> norm_num
  rw [← Finset.sum_mul_sum, hp.total, one_mul]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior
end
