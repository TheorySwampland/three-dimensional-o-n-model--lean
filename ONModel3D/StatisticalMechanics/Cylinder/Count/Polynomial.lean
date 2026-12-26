module

public import ONModel3D.StatisticalMechanics.Cylinder.Count.Bound
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-! A polynomial test uses only a finite list of moments, with explicit dependence on their accuracy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Count

open Set

variable {ι κ : Type} {B M : ℝ}
variable {s : Series ι} {t : Series κ} {f g : ℝ → ℝ} {ε δ : ℝ}

def coefSum (p : Polynomial ℝ) := ∑ k ∈ Finset.range (p.natDegree + 1), |p.coeff k|

theorem coefSum_nonneg (p : Polynomial ℝ) : 0 ≤ coefSum p :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem Series.Control.polynomial (h : s.Control B M) (p : Polynomial ℝ) :
    s.test (fun x => p.eval x) =
      ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * s.moment k := by
  have hu (k : ℕ) : HasSum (fun i => p.coeff k * (s.weight i * s.x i ^ k))
      (p.coeff k * s.moment k) :=
    (h.hasSum (continuous_id.pow k)).mul_left _
  refine (h.hasSum p.continuous).unique ((hasSum_sum fun k _ => hu k).congr_fun fun i => ?_)
  rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _

theorem polynomial_le (hs : s.Control B M) (ht : t.Control B M) (p : Polynomial ℝ)
    (hm : ∀ k ≤ p.natDegree, |s.moment k - t.moment k| ≤ δ) :
    |s.test (fun x => p.eval x) - t.test (fun x => p.eval x)| ≤ coefSum p * δ := by
  rw [hs.polynomial, ht.polynomial, ← Finset.sum_sub_distrib, coefSum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (hm k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    (abs_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Count
end
