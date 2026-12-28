module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Forward differences of a bounded holomorphic interpolant

Each difference costs a disk of radius 32 times the available scale.
The holomorphic term contracts by the relative stride divided by 16, while the discrepancy
between the interpolant and the samples grows by at most a factor two.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide

open Metric Function

variable {P : ℂ → ℂ} {u d r M ε : ℝ} {m : ℕ}

private theorem disk_step (hu : 0 < u) (hud : u ≤ d) (hP : Differentiable ℂ P)
    (hb : ∀ z ∈ ball (0 : ℂ) (r + 32 * d), ‖P z‖ ≤ M)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) : ‖P (z + u) - P z‖ ≤ M * (u / (16 * d)) := by
  have hd := hu.trans_le hud
  have hsub : ball z (32 * d) ⊆ ball 0 (r + 32 * d) :=
    ball_subset_ball' (by linarith only [mem_ball.mp hz])
  have hmap : Set.MapsTo P (ball z (32 * d)) (closedBall (P z) (2 * M)) := by
    intro y hy
    rw [mem_closedBall,dist_eq_norm,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hb _ (hsub hy))
      (hb _ (hsub (mem_ball_self (by positivity)))))
  have hs : z + (u : ℂ) ∈ ball z (32 * d) := by
    rw [mem_ball,dist_self_add_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu]
    linarith
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hP.differentiableOn hmap hs
  rw [dist_self_add_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu,dist_eq_norm] at h
  refine h.trans_eq ?_
  field_simp
  ring

theorem disk_difference (hu : 0 < u) (hud : u ≤ d) (hP : Differentiable ℂ P)
    (hb : ∀ z ∈ ball (0 : ℂ) (r + m * (32 * d)), ‖P z‖ ≤ M)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) {f : ℕ → ℝ}
    (he : ∀ j ≤ m, ‖(f j : ℂ) - P (z + j * u)‖ ≤ ε) :
    |(fwdDiff 1)^[m] f 0| ≤ M * (u / (16 * d) : ℝ) ^ m + 2 ^ m * ε := by
  induction m generalizing P M ε f with
  | zero =>
    have h := he 0 le_rfl
    simp only [Nat.cast_zero,zero_mul,add_zero] at h hb
    have h' := (norm_le_norm_sub_add (f 0 : ℂ) (P z)).trans (add_le_add h (hb z hz))
    simpa only [iterate_zero_apply,Complex.norm_real,Real.norm_eq_abs,pow_zero,mul_one,one_mul,
      add_comm M] using h'
  | succ m ih =>
    let Q (y : ℂ) := P (y + u) - P y
    have hQ : Differentiable ℂ Q :=
      (hP.comp (differentiable_id.add_const (u : ℂ))).sub hP
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc] at hb
    have hsample (j : ℕ) (hj : j ≤ m) :
        ‖((fwdDiff 1 f j : ℝ) : ℂ) - Q (z + j * u)‖ ≤ 2 * ε := by
      have h₁ := he (j+1) (Nat.succ_le_succ hj)
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc] at h₁
      simp only [Q,fwdDiff,Complex.ofReal_sub]
      rw [sub_sub_sub_comm,two_mul]
      exact (norm_sub_le _ _).trans (add_le_add h₁ (he j (hj.trans (Nat.le_succ m))))
    have h := ih hQ (fun _ hy => disk_step hu hud hP hb hy) hsample
    rw [iterate_succ_apply]
    exact h.trans_eq (by rw [pow_succ,pow_succ]; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide
end
