module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith

/-! Strong convergence of the powers of a positive self-adjoint contraction.
The even matrix coefficients are squared norms. Each odd coefficient
dominates the next even one, so their common lower bound controls the
distance between any two iterates. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared

open Filter
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem contraction_sq_le_inner (P : E →L[ℝ] E)
    (hpos : ∀ x, 0 ≤ ⟪x,P x⟫_ℝ) (hsym : ∀ x y, ⟪P x,y⟫_ℝ = ⟪x,P y⟫_ℝ)
    (hcon : ∀ x, ‖P x‖ ≤ ‖x‖) (z : E) :
    ‖P z‖ ^ 2 ≤ ⟪z,P z⟫_ℝ := by
  have hu : ⟪P z,P (P z)⟫_ℝ ≤ ‖P z‖ ^ 2 := by
    rw [sq]
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hcon (P z)) (norm_nonneg _))
  have hl := hpos (z - P z)
  simp only [map_sub,inner_sub_left,inner_sub_right,← hsym z (P z),
    real_inner_self_eq_norm_sq] at hl
  linarith

private theorem inner_pow_add (P : E →L[ℝ] E)
    (hsym : ∀ x y, ⟪P x,y⟫_ℝ = ⟪x,P y⟫_ℝ) (x : E) (m n : ℕ) :
    ⟪(P ^ m) x,(P ^ n) x⟫_ℝ = ⟪x,(P ^ (m+n)) x⟫_ℝ := by
  have hs : (P : E →ₗ[ℝ] E).IsSymmetric := hsym
  have hm : ((P ^ m : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric := by
    rw [ContinuousLinearMap.toLinearMap_pow]
    exact hs.pow m
  rw [pow_add,mul_apply_eq_comp]
  exact hm x ((P ^ n) x)

/-- A positive self-adjoint contraction on a real Hilbert space converges
strongly under iteration, with a fixed vector as limit for each input. -/
theorem tendsto_pow_of_positive_contraction [CompleteSpace E] (P : E →L[ℝ] E)
    (hpos : ∀ x, 0 ≤ ⟪x,P x⟫_ℝ) (hsym : ∀ x y, ⟪P x,y⟫_ℝ = ⟪x,P y⟫_ℝ)
    (hcon : ∀ x, ‖P x‖ ≤ ‖x‖) (x : E) :
    ∃ y : E, P y = y ∧ Tendsto (fun n : ℕ => (P ^ n) x) atTop (𝓝 y) := by
  let a := fun n : ℕ => ‖(P ^ n) x‖ ^ 2
  let L := ⨅ n, a n
  have ha : Antitone a := by
    apply antitone_nat_of_succ_le
    intro n
    simp only [a,pow_succ' P n,mul_apply_eq_comp]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hcon _)
  have hb : BddBelow (Set.range a) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact sq_nonneg _
  have hL (n : ℕ) : L ≤ ‖(P ^ n) x‖ ^ 2 := ciInf_le hb n
  have hlower (k : ℕ) : L ≤ ⟪x,(P ^ k) x⟫_ℝ := by
    obtain ⟨n,rfl | rfl⟩ := Nat.even_or_odd' k
    · rw [two_mul,← inner_pow_add P hsym x,real_inner_self_eq_norm_sq]
      exact hL n
    · rw [two_mul,Nat.add_assoc,← inner_pow_add P hsym x,pow_succ' P n,mul_apply_eq_comp]
      have h := hL (n+1)
      rw [pow_succ' P n,mul_apply_eq_comp] at h
      exact h.trans (contraction_sq_le_inner P hpos hsym hcon _)
  have hc : CauchySeq (fun n : ℕ => (P ^ n) x) := by
    refine cauchySeq_of_le_tendsto_0 (fun k => Real.sqrt (2 * (a k - L))) ?_ ?_
    · intro m n k hm hn
      rw [dist_eq_norm]
      apply Real.le_sqrt_of_sq_le
      rw [norm_sub_sq_real,inner_pow_add P hsym x]
      change a m - 2 * ⟪x,(P ^ (m+n)) x⟫_ℝ + a n ≤ 2 * (a k - L)
      linarith only [ha hm,ha hn,hlower (m+n)]
    · have ht : Tendsto a atTop (𝓝 L) := tendsto_atTop_ciInf ha hb
      simpa only [sub_self,mul_zero,Real.sqrt_zero] using ((ht.sub_const L).const_mul 2).sqrt
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨y,?_,hy⟩
  have ht : Tendsto (fun n : ℕ => P^[n] x) atTop (𝓝 y) := by
    simpa only [pow_apply_eq_iterate] using hy
  exact isFixedPt_of_tendsto_iterate ht P.continuous.continuousAt

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared
end
