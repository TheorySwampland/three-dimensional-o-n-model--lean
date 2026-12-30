module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Transverse.Window
public import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On the outside of a circle a small lens is star-convex about a
point on the outward radius. This gives the required local
connectedness on both sides without choosing angular charts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Transverse

open Set Metric
open scoped Topology ComplexConjugate

variable {N S T : Set ℂ} {p q c x y z u v : ℂ} {r s t d ρ ε C : ℝ}

private theorem combination (x y p : ℂ) {a b : ℝ} (h : a+b = 1) :
    dist (a • x + b • y) p ^ 2 =
      a * dist x p ^ 2 + b * dist y p ^ 2 - a*b * dist x y ^ 2 := by
  rw [show b = 1-a by linarith only [h]]
  simp only [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,Complex.add_re,Complex.add_im,Complex.real_smul,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

private theorem between {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b = 1)
    (hr : 0 < r) (hu : r^2 + dist u x ^ 2 < dist u p ^ 2)
    (hx : r < dist x p) : r < dist (a • u + b • x) p := by
  rcases ha.eq_or_lt with h|h
  · rw [← h,zero_add] at he
    simpa only [← h,he,zero_smul,zero_add,one_smul] using hx
  apply (sq_lt_sq₀ hr.le dist_nonneg).mp
  rw [combination u x p he]
  have h₁ := mul_lt_mul_of_pos_left hu h
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hx.le 2) hb
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ha
    (show b ≤ 1 by linarith only [ha,he])) (sq_nonneg (dist u x))
  linarith only [h₁,h₂,h₃,congrArg (fun v => v*r^2) he]

theorem outer_lens (hz : dist z p = r) (hr : 0 < r) (hε : 0 < ε) (hs : 4*ε < r) :
    IsPreconnected (ball z ε ∩ (closedBall p r)ᶜ) := by
  let t := ε / 2 / r
  have ht : 0 < t := by unfold t; positivity
  have he : t*r = ε/2 := div_mul_cancel₀ _ hr.ne'
  let u := t • (z-p) + z
  have hu : dist u z = ε/2 := by
    rw [dist_eq_norm,show u-z = t • (z-p) by unfold u; rw [add_sub_cancel_right],
      norm_smul,Real.norm_of_nonneg ht.le,← dist_eq_norm,hz,he]
  have hp : dist u p = r + ε/2 := by
    have h : u-p = (t+1) • (z-p) := by rw [add_smul,one_smul]; exact add_sub_assoc ..
    rw [dist_eq_norm,h,norm_smul,Real.norm_of_nonneg (by positivity),← dist_eq_norm,hz,
      add_mul,one_mul,he,add_comm]
  have ho : u ∈ ball z ε := mem_ball.mpr (hu.trans_lt (half_lt_self hε))
  have hy : u ∈ (closedBall p r)ᶜ := by
    rw [mem_compl_iff,mem_closedBall,hp]
    linarith only [hε]
  suffices h : StarConvex ℝ u (ball z ε ∩ (closedBall p r)ᶜ) from
    (h.isPathConnected ⟨ho,hy⟩).isConnected.isPreconnected
  intro x hx a b ha hb hab
  refine ⟨convex_ball z ε ho hx.1 ha hb hab,?_⟩
  rw [mem_compl_iff,mem_closedBall,not_le]
  have hd : dist u x < 2*ε := by
    linarith only [hu,mem_ball.mp hx.1,dist_triangle_right u x z,hε]
  have hl : r^2 + dist u x ^ 2 < dist u p ^ 2 := by
    rw [hp]
    linarith only [mul_lt_mul_of_pos_right hs hε,(sq_lt_sq₀ dist_nonneg
      (mul_nonneg two_pos.le hε.le)).mpr hd,sq_nonneg ε]
  exact between ha hb hab hr hl (lt_of_not_ge (mt mem_closedBall.mpr hx.2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Transverse
