module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Row
public import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Positivity

/-! A finite filtration controls the inverse of a triangular
average even if its deviation from the identity is large.
Only the perturbation of the average needs to be small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology

open Finset

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {C b D γ r a : ℝ} {M : ℕ}

variable {N : U →L[ℝ] U} {k : ℕ} {K : ℝ}

def total (k : ℕ) (K : ℝ) := ∑ i ∈ range k, K^i

theorem nilpotent (F : ℕ → Submodule ℝ U) (h₀ : F 0 = ⊤) (hk : F k = ⊥)
    (h : ∀ j < k, ∀ x ∈ F j, N x ∈ F (j+1)) : N^k = 0 := by
  have he (x : U) (n : ℕ) (hn : n ≤ k) : (N^n) x ∈ F n := by
    induction n with
    | zero => rw [h₀]; exact Submodule.mem_top
    | succ n ih =>
      rw [pow_succ']
      exact h n hn _ (ih (Nat.le_of_succ_le hn))
  ext x
  have hx := he x k le_rfl
  rw [hk] at hx
  exact (Submodule.mem_bot ℝ).mp hx

theorem series_le (hn : ∀ x, ‖N x‖ ≤ K * ‖x‖) (hK : 0 ≤ K) (k : ℕ) (x : U) :
    ‖(∑ i ∈ range k, N^i) x‖ ≤ total k K * ‖x‖ := by
  have hp (n : ℕ) : ‖(N^n) x‖ ≤ K^n * ‖x‖ := by
    induction n with
    | zero => rw [pow_zero,pow_zero,one_mul]; exact le_rfl
    | succ n ih =>
      rw [pow_succ',pow_succ',mul_assoc]
      exact (hn _).trans (mul_le_mul_of_nonneg_left ih hK)
  rw [_root_.sum_apply,total,sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => hp i)

theorem correction [CompleteSpace U] {D₀ D₁ : U →L[ℝ] U} {η : ℝ}
    (hN : (1-D₀)^k = 0) (hn : ∀ x, ‖x - D₀ x‖ ≤ K*‖x‖) (hK : 0 ≤ K)
    (hη : 0 ≤ η) (hsmall : η*total k K ≤ 1/2)
    (hd : ∀ x, ‖D₀ x - D₁ x‖ ≤ η*‖x‖) :
    ∃ W : U →L[ℝ] U, (∀ x, D₁ (W x) = x) ∧ ‖W‖ ≤ 2*total k K := by
  let N := 1-D₀
  let S := ∑ i ∈ range k, N^i
  have hi : D₀*S = 1 := by
    have he := mul_neg_geom_sum (1-D₀) k
    rw [sub_sub_cancel,hN,sub_zero] at he
    exact he
  have hs (x : U) : ‖S x‖ ≤ total k K * ‖x‖ := series_le (N := N) hn hK k x
  have ht : 0 ≤ total k K := by unfold total; positivity
  have hh : ‖1 - D₁.comp S‖ ≤ 1/2 := by
    refine (1 - D₁.comp S).opNorm_le_bound (by norm_num) fun x => ?_
    change ‖x - D₁ (S x)‖ ≤ _
    have hu : D₀ (S x) = x := DFunLike.congr_fun hi x
    calc
      _ = ‖D₀ (S x) - D₁ (S x)‖ := by rw [hu]
      _ ≤ η * (total k K * ‖x‖) := (hd _).trans (mul_le_mul_of_nonneg_left (hs _) hη)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
  obtain ⟨W,hw,hw'⟩ := Reference.Boundary.correction D₁ S hh
  refine ⟨S.comp W,hw,(S.comp W).opNorm_le_bound (by positivity) fun x => ?_⟩
  have hu := (W.le_opNorm x).trans (mul_le_mul_of_nonneg_right hw' (norm_nonneg _))
  rw [mul_comm 2,mul_assoc]
  exact (hs (W x)).trans (mul_le_mul_of_nonneg_left hu ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end
