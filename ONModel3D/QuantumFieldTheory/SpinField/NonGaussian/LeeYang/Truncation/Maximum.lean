module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation.Jet
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation.Boundary

/-! Bound a source remainder on the full disk after dividing out its zero at the origin. The estimate depends only on the finite jet and one normalization value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation

open Polynomial Filter Set
open scoped Topology
open Complex (I)
open StatisticalMechanics.LeeYang
open Pole (Resolves blade)
variable {p q u : ℝ[X]} {d n k : ℕ} {s t r R A B : ℝ} {z : ℂ}

theorem Control.circle (h : Control p q k) (hk : 0 < k) (hn : k ≤ n) (hr : 1 ≤ R)
    (hu : q - cut p q (n+1) * p = X^(n+1)*u)
    (hz : ‖z‖ = R) (hp : read p z ≠ 0) :
    R * ‖cap R z ^ k * (read u z / read p z)‖ ≤
      14^k * ‖read q I / read p I‖ + 2^k * size p.coeff q.coeff (n+1) := by
  have hR : 0 < R := one_pos.trans_le hr
  have he : z^(n+1) * (cap R z ^ k * (read u z / read p z)) =
      cap R z ^ k * (read q z / read p z) - cap R z ^ k * read (cut p q (n+1)) z := by
    have hv := congrArg (aeval z) hu
    simp only [map_sub,map_mul,map_pow,aeval_X] at hv
    dsimp [read] at *
    field_simp
    linear_combination -(cap R z ^ k) * hv
  apply le_of_mul_le_mul_left _ (pow_pos hR n)
  rw [← mul_assoc,← pow_succ,← hz,← norm_pow,← norm_mul,hz,he]
  refine (norm_sub_le ..).trans ?_
  rw [mul_add]
  apply add_le_add
  · refine (h.boundary hk hr hz).trans ?_
    rw [mul_pow,← mul_assoc,mul_comm (R^n)]
    gcongr
  · rw [norm_mul,norm_pow,mul_left_comm (R^n)]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (cap_le hR hz) k)
      (cut_le _ _ n hr hz.le) (norm_nonneg _) (by positivity)

theorem Control.disk (h : Control p q k) (hk : 0 < k) (hn : k ≤ n) (hr : 1 ≤ R)
    (hu : q - cut p q (n+1) * p = X^(n+1)*u)
    (hp : ∀ w : ℂ, ‖w‖ ≤ R → read p w ≠ 0)
    (hz : ‖z‖ ≤ R) :
    R * ‖cap R z ^ k * (read u z / read p z)‖ ≤
      14^k * ‖read q I / read p I‖ + 2^k * size p.coeff q.coeff (n+1) := by
  have hR : 0 < R := one_pos.trans_le hr
  rw [mul_comm,← le_div_iff₀ hR]
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (f := fun w => cap R w ^ k * (read u w / read p w)) (U := Metric.ball (0:ℂ) R) Metric.isBounded_ball
  · refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ hR.ne']
    refine DifferentiableOn.mul ?_ ((read_diff _).differentiableOn.div
      (read_diff _).differentiableOn fun w hw => hp w (by simpa using hw))
    unfold cap
    fun_prop
  · intro w hw
    have hw' : ‖w‖ = R := by simpa [frontier_ball _ hR.ne'] using hw
    rw [le_div_iff₀ hR,mul_comm]
    exact h.circle hk hn hr hu hw' (hp _ hw'.le)
  simpa [closure_ball _ hR.ne'] using hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation
end
