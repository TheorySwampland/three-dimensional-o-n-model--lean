module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Branch.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Branch.Contraction.Disc
import Mathlib.Tactic.Choose

/-! The zero near a linear function is the unique fixed point of
`u ↦ u - F (w,u) / c`. The iterates are holomorphic in the parameter
and converge uniformly on its ball. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Branch

open Filter Metric
open scoped Topology

theorem contraction {F : Family} {z : ℂ} {r : ℝ} (he : Entire F) {c : ℂ}
    (hc : c ≠ 0) (hb : ∀ w ∈ ball z r, ∀ u : ℂ, ‖u‖ ≤ 2 → ‖F (w,u) - u*c‖ ≤ ‖c‖/4) :
    ∃ s, Graph F z r 1 s := by
  let T (w u : ℂ) := u - F (w,u) / c
  have hT (w : ℂ) : Differentiable ℂ (T w) :=
    differentiable_id.sub ((he.right w).div_const c)
  have hsmall (w : ℂ) (hw : w ∈ ball z r) (u : ℂ) (hu : ‖u‖ ≤ 2) : ‖T w u‖ ≤ 1/4 := by
    have heq : T w u = (u*c - F (w,u)) / c := by
      unfold T
      rw [sub_div, mul_div_cancel_right₀ _ hc]
    rw [heq, norm_div, norm_sub_rev, div_le_iff₀ (norm_pos_iff.mpr hc)]
    exact (hb w hw u hu).trans_eq (by ring)
  have hfix (w : ℂ) (hw : w ∈ ball z r) := disk_fixed (hT w) (hsmall w hw)
  choose! s hs using hfix
  let f (n : ℕ) (w : ℂ) := (T w)^[n] 0
  have hf (n : ℕ) : DifferentiableOn ℂ (f n) (ball z r) := by
    induction n with
    | zero => exact differentiableOn_const 0
    | succ n ih =>
      have hstep : f (n+1) = fun w => T w (f n w) :=
        funext fun w => Function.iterate_succ_apply' (T w) n 0
      rw [hstep]
      exact ih.sub ((he.curve isOpen_ball differentiableOn_id ih).div_const c)
  have ht : TendstoUniformlyOn f s atTop (ball z r) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num)
    filter_upwards [hp.eventually_lt_const hε] with n hn w hw
    exact ((hs w hw).2.2.2 n).trans_lt hn
  refine ⟨s, ht.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall hf) isOpen_ball,
    fun w hw => ?_⟩
  have hroot (u : ℂ) : T w u = u ↔ F (w,u) = 0 := by
    unfold T
    rw [sub_eq_self, div_eq_zero_iff, or_iff_left hc]
  obtain ⟨hm, heq, hu, _⟩ := hs w hw
  exact ⟨hm, (hroot _).mp heq, fun u h₁ h₂ => hu u h₁ ((hroot u).mpr h₂)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Branch
