module

public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! A normalized logarithm on a zero-free disk. No parity assumption
is made on the source, so the imaginary third-order term is retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cone

open Metric Filter
open scoped Topology

structure Disk (f : ℂ → ℂ) (R K : ℝ) : Prop where
  radius : 0 < R
  cost : 0 < K
  hol : Differentiable ℂ f
  origin : f 0 = 1
  nonzero : ∀ z ∈ ball (0:ℂ) R, f z ≠ 0
  bound : ∀ z ∈ ball (0:ℂ) R, ‖f z‖ ≤ Real.exp K

structure Branch (f L : ℂ → ℂ) (R K : ℝ) : Prop extends Disk f R K where
  analytic : DifferentiableOn ℂ L (ball (0:ℂ) R)
  zero : L 0 = 0
  exp : ∀ z ∈ ball (0:ℂ) R, f z = Complex.exp (L z)
  score : ∀ z ∈ ball (0:ℂ) R, HasDerivAt L (deriv f z / f z) z

variable {f L : ℂ → ℂ} {R K : ℝ}

theorem Disk.branch (h : Disk f R K) : ∃ L : ℂ → ℂ, Branch f L R K := by
  have hd : Differentiable ℂ (deriv f) := fun z =>
    ((h.hol.differentiableOn.analyticOnNhd isOpen_univ).deriv z (Set.mem_univ z)).differentiableAt
  have hg : DifferentiableOn ℂ (fun z => deriv f z / f z) (ball 0 R) :=
    fun z hz => ((hd z).fun_div (h.hol z) (h.nonzero z hz)).differentiableWithinAt
  obtain ⟨M, hM0, hM⟩ := hg.isExactOn_ball.with_val_at 0 0
  refine ⟨M, h, fun z hz => (hM z hz).differentiableAt.differentiableWithinAt, hM0, ?_, hM⟩
  intro z hz
  have he (w : ℂ) (hw : w ∈ ball 0 R) :
      HasDerivAt (fun w => f w * Complex.exp (-M w)) 0 w := by
    refine ((h.hol w).hasDerivAt.fun_mul (hM w hw).fun_neg.cexp).congr_deriv ?_
    field_simp [h.nonzero w hw]
    ring
  have hi := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0:ℂ) R).isPreconnected
    (fun w hw => (he w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (he w hw).deriv) hz (mem_ball_self h.radius)
  simp only [hM0, h.origin, neg_zero, Complex.exp_zero, mul_one] at hi
  rwa [Complex.exp_neg, ← div_eq_mul_inv, div_eq_one_iff_eq (Complex.exp_ne_zero _)] at hi

theorem Branch.bound_half (h : Branch f L R K) {z : ℂ} (hz : z ∈ closedBall (0:ℂ) (R/2)) :
    ‖L z‖ ≤ 2 * K := by
  have hr := h.radius
  have hk := h.cost
  have hz' := mem_closedBall_zero_iff.mp hz
  have he := Complex.borelCaratheodory_zero hk h.analytic (fun w hw => (by
    have hw' := h.bound w hw
    rw [h.exp w hw, Complex.norm_exp] at hw'
    exact Real.exp_le_exp.mp hw' : (L w).re ≤ K)) hr
      (closedBall_subset_ball (half_lt_self hr) hz) h.zero
  refine he.trans ((div_le_iff₀ (by linarith only [hz', hr])).mpr ?_)
  nlinarith only [hz', hk]

theorem Branch.cauchy (h : Branch f L R K) (n : ℕ) :
    ‖iteratedDeriv n L 0‖ ≤ (n.factorial:ℝ) * (2*K) / (R/2)^n := by
  have hr := h.radius
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (half_pos hr)
    (h.analytic.diffContOnCl_ball (closedBall_subset_ball (half_lt_self hr)))
    fun _ hw => h.bound_half (sphere_subset_closedBall hw)

theorem Branch.recurrence (h : Branch f L R K) (n : ℕ) :
    iteratedDeriv (n+1) f 0 = ∑ i ∈ Finset.range (n+1), n.choose i *
      iteratedDeriv (i+1) L 0 * iteratedDeriv (n-i) f 0 := by
  have hd : deriv f =ᶠ[𝓝 0] deriv L * f := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self h.radius)] with z hz
    rw [Pi.mul_apply, (h.score z hz).deriv, div_mul_cancel₀ _ (h.nonzero z hz)]
  have ha : AnalyticAt ℂ L 0 :=
    h.analytic.analyticAt (isOpen_ball.mem_nhds (mem_ball_self h.radius))
  have hb : AnalyticAt ℂ f 0 := h.hol.differentiableOn.analyticAt Filter.univ_mem
  rw [iteratedDeriv_succ', hd.iteratedDeriv_eq n,
    iteratedDeriv_mul ha.deriv.contDiffAt hb.contDiffAt]
  simp only [iteratedDeriv_succ' (f := L)]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cone
end
