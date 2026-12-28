module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A geometric bound at one center gives uniform first derivative estimates on a smaller ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart

open Filter
open scoped Topology

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : X → V} {o x y : X} {r C : ℝ}

/-- A geometric bound on the positive degrees at a single center. -/
def Majorant (f : X → V) (o : X) (r C : ℝ) : Prop :=
  ∃ p : FormalMultilinearSeries ℝ X V,
    HasFPowerSeriesOnBall f p o (ENNReal.ofReal r) ∧
    ∀ n : ℕ, ‖p (n+1)‖ * (2*r)^n ≤ C

omit [NormedSpace ℝ X] in
private theorem ball {x : X} (hx : x ∈ Metric.ball o r) :
    x ∈ Metric.eball o (ENNReal.ofReal r) := by
  rw [Metric.mem_eball,edist_dist]
  exact ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt (Metric.mem_ball.mp hx)) |>.mpr hx

private theorem geometric :
    HasSum (fun n : ℕ => (n+1:ℝ)*(1/2:ℝ)^n) 4 := by
  have h : ‖(1/2:ℝ)‖ < 1 := by norm_num
  have ht := (hasSum_coe_mul_geometric_of_norm_lt_one h).add
    (hasSum_geometric_of_norm_lt_one h)
  simp only [add_mul,one_mul]
  convert ht using 1
  norm_num

theorem Majorant.difference (h : Majorant f o r C) (hx : x ∈ Metric.ball o r)
    (hy : y ∈ Metric.ball o r) : ‖f x - f y‖ ≤ 4*C*‖x-y‖ := by
  obtain ⟨p,hp,hc⟩ := h
  have hs : HasSum (fun n : ℕ => p (n+1) (fun _ => x-o) - p (n+1) (fun _ => y-o))
      (f x - f y) := by
    convert (hasSum_nat_add_iff' 1).mpr
      ((hp.hasSum_sub (ball hx)).sub (hp.hasSum_sub (ball hy))) using 1
    rw [Finset.sum_range_one,hp.coeff_zero,hp.coeff_zero,sub_self,sub_zero]
  have hh := (geometric.mul_right C).mul_right ‖x-y‖
  apply hs.norm_le_of_bounded hh
  intro n
  have hxy := max_le (Metric.mem_ball.mp hx).le (Metric.mem_ball.mp hy).le
  rw [dist_eq_norm,dist_eq_norm] at hxy
  have he : ‖p (n+1) (fun _ => x-o) - p (n+1) (fun _ => y-o)‖ ≤
      ‖p (n+1)‖ * (n+1:ℝ) * max ‖x-o‖ ‖y-o‖ ^ n * ‖x-y‖ := by
    simpa only [Fintype.card_fin,pi_norm_const,Pi.sub_def,sub_sub_sub_cancel_right,
      Nat.succ_sub_one,Nat.cast_add,Nat.cast_one] using!
      (p (n+1)).norm_image_sub_le (fun _ => x-o) (fun _ => y-o)
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  calc
    _ ≤ ‖p (n+1)‖ * (n+1:ℝ) * r ^ n := by gcongr
    _ = (n+1:ℝ) * (1/2:ℝ)^n * (‖p (n+1)‖ * (2*r)^n) := by
      rw [mul_assoc (n+1:ℝ),show (1/2:ℝ)^n * (‖p (n+1)‖ * (2*r)^n) = ‖p (n+1)‖ * r^n by
        rw [mul_left_comm,← mul_pow,show (1/2:ℝ)*(2*r) = r by ring]]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hc n) (by positivity)

theorem Majorant.derivative [CompleteSpace V] (h : Majorant f o r C)
    (hx : x ∈ Metric.ball o r) :
    DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x‖ ≤ 4*C := by
  obtain ⟨p,hp,hc⟩ := h
  have h₀ : 0 ≤ C := (norm_nonneg (p 1)).trans
    (by simpa using hc 0)
  refine ⟨(hp.analyticAt_of_mem (ball hx)).differentiableAt,
    norm_fderiv_le_of_lip' ℝ (by positivity) ?_⟩
  filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
  exact Majorant.difference ⟨p,hp,hc⟩ hy hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart
end
