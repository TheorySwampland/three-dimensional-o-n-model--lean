module

public import NonzeroQFT.TorusBoundaryComparisonSpin
import Mathlib.Tactic.Ring

/-! Single-bond deletion in the finite comparison of scalar-phase/README.md,
section 7.1. Both ensembles have the same coupling on the deleted bond.
Cross multiplication leaves each expectation affine in the exterior law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open Filter
open scoped Topology

open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E] {S : Finset E} {e : E}

theorem numerator_erase (t : E → V → ℕ) (k : E → ℝ) (he : e ∈ S) (p : V → ℕ) :
    numerator (S.erase e) t k p = Real.cosh (k e) * numerator S t k p -
      Real.sinh (k e) * numerator S t k (p + t e) := by
  have h (σ : V → Bool) :
      boltzmann (S.erase e) t k σ =
        boltzmann S t k σ * (Real.cosh (k e) - Real.sinh (k e) * monomial (t e) σ) := by
    have h' := exp_mul_monomial (-(k e)) (t e) σ
    rw [Real.cosh_neg,Real.sinh_neg,neg_mul,neg_mul,← sub_eq_add_neg] at h'
    rw [← h',boltzmann,boltzmann,← Real.exp_add,← sub_eq_add_neg]
    exact congrArg Real.exp (eq_sub_of_add_eq (Finset.sum_erase_add _ _ he))
  rw [numerator,numerator,numerator,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun σ _ => by rw [h,monomial_add]; ring

theorem normalized_erase (t : E → V → ℕ) (k : E → ℝ) (he : e ∈ S) (p : V → ℕ) :
    Real.cosh (k e) * expectation S t k p - Real.sinh (k e) * expectation S t k (p+t e) =
      numerator (S.erase e) t k p / numerator S t k 0 := by
  rw [numerator_erase t k he,expectation,expectation,← mul_div_assoc,← mul_div_assoc,sub_div]

theorem partition_erase (t : E → V → ℕ) (k : E → ℝ) (he : e ∈ S) :
    Real.cosh (k e) - Real.sinh (k e) * expectation S t k (t e) =
      numerator (S.erase e) t k 0 / numerator S t k 0 := by
  have h := normalized_erase t k he 0
  rw [zero_add,show expectation S t k 0 = 1 from div_self (partition_pos S t k).ne',mul_one] at h
  exact h

theorem delete_compare (t : E → V → ℕ) (k K : E → ℝ)
    (h : ∀ i ∈ S, |k i| ≤ K i) (he : e ∈ S) (hke : k e = K e) (p : V → ℕ) :
    (Real.cosh (K e) * expectation S t k p -
      Real.sinh (K e) * expectation S t k (p+t e)) *
        (Real.cosh (K e) - Real.sinh (K e) * expectation S t K (t e)) ≤
    (Real.cosh (K e) * expectation S t K p -
      Real.sinh (K e) * expectation S t K (p+t e)) *
        (Real.cosh (K e) - Real.sinh (K e) * expectation S t k (t e)) := by
  have hh := (le_abs_self _).trans (abs_expectation_le_of_abs_coupling_le
    (S.erase e) t k K (fun i hi => h i (Finset.mem_of_mem_erase hi)) p)
  have hs := (div_le_div_iff₀ (partition_pos (S.erase e) t k)
    (partition_pos (S.erase e) t K)).mp hh
  rw [normalized_erase t K he, partition_erase t K he, ← hke, normalized_erase t k he,
    partition_erase t k he,div_mul_div_comm,div_mul_div_comm,
    mul_comm (numerator S t K 0) (numerator S t k 0)]
  exact div_le_div_of_nonneg_right hs (mul_pos (partition_pos S t k) (partition_pos S t K)).le

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
end
