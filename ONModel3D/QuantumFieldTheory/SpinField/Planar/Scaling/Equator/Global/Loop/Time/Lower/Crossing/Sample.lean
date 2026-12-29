module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Crossing.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Sample.Taylor
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Convert accurate lattice values to uniform exponential accuracy on a disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Crossing

open Set Filter Metric Real
open scoped Topology

private theorem absorb_two {u x y : ℝ} (hu : 1 ≤ u) (h : u+x ≤ y) :
    2 * exp x ≤ exp y := by
  have he : 2 ≤ exp u := exp_one_gt_two.le.trans (exp_le_exp.mpr hu)
  refine (mul_le_mul_of_nonneg_right he (exp_pos x).le).trans ?_
  rw [← exp_add,exp_le_exp]
  exact h

theorem lattice_disk {g : ℂ → ℂ} {L u : ℝ} {n : ℕ} {c : ℂ}
    (hL : 0 < L) (hu : 1 ≤ u) (hn : (n:ℝ) ≤ u) (hn' : u < n+1)
    (hc : c ≠ 0) (hv : ‖c‖ * n ≤ exp (-32) * L)
    (hd : DifferentiableOn ℂ g (closedBall 0 L))
    (hb : ∀ z ∈ closedBall (0:ℂ) L, ‖g z‖ ≤ exp u)
    (hg : ∀ j : ℕ, j ≤ n → ‖g (c*j)‖ ≤ exp (-30*u))
    {z : ℂ} (hz : ‖z‖ ≤ ‖c‖ * n) : ‖g z‖ ≤ exp (-20*u) := by
  have hq : exp (-32) ≤ 1/2 :=
    (exp_le_exp.mpr (by norm_num : (-32:ℝ) ≤ -1)).trans exp_neg_one_lt_half.le
  obtain ⟨P,hP,herr⟩ := Light.Frequency.analytic_polynomial hL
    (hd.mono closure_ball_subset_closedBall).diffContOnCl
    (fun _ h => hb _ (sphere_subset_closedBall h)) (exp_pos _).le hq n
  have he (w : ℂ) (hw : ‖w‖ ≤ ‖c‖ * n) :
      ‖g w - P.eval w‖ ≤ exp (-30*u) := by
    refine (herr _ (hw.trans hv)).trans ?_
    rw [← exp_natCast_mul,mul_assoc,← exp_add]
    apply absorb_two hu
    push_cast
    linarith only [hn']
  have hnode (j : ℕ) (hj : j ≤ n) : ‖P.eval (c*j)‖ ≤ exp (-29*u) := by
    have hw : ‖c*(j:ℂ)‖ ≤ ‖c‖ * n := by
      rw [norm_mul,Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) (norm_nonneg _)
    have h₁ := norm_sub_norm_le (P.eval (c*j)) (g (c*j))
    rw [norm_sub_rev] at h₁
    have h₂ := absorb_two hu (by linarith : u + -30*u ≤ -29*u)
    linarith only [h₁,h₂,he _ hw,hg j hj]
  have hp := polynomial_disk_bound P hc hP (exp_pos _).le hnode hz
  rw [← exp_add] at hp
  have hp' := hp.trans (exp_le_exp.mpr (by linarith only [hn] :
    8*(n:ℝ) + -29*u ≤ -21*u))
  have he' := (he z hz).trans (exp_le_exp.mpr (by linarith only [hu] : -30*u ≤ -21*u))
  have h₂ := absorb_two hu (by linarith : u + -21*u ≤ -20*u)
  linarith only [norm_sub_norm_le (g z) (P.eval z),hp',he',h₂]

end Crossing

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
