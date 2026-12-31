module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Seam.Box
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The symmetric increment of the chart loses the linear term.
After reinserting the vanishing factor, the two seam errors are
quadratic and cubic in the strip width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Seam

open Critical.Interaction (radius)
open Real Set Filter
open Radial (factor z u w den)
open Split (face smoothPart)
open Collar (shape)
open QFTInfra.Foundation (Point)
open scoped Topology ContDiff

variable {d c κ s t y r r' K : ℝ} {f : ℝ → ℝ}

theorem middle_dist (r t t' y : ℝ) :
    dist (r,t,y) (r,t',y) = |t-t'| := by
  simp only [Prod.dist_eq,dist_self,Real.dist_eq,max_eq_left (abs_nonneg (t-t')),
    max_eq_right (abs_nonneg (t-t'))]

theorem Uniform.linear (h : Uniform d κ K) (hr : r ∈ Icc (0:ℝ) 2)
    (ht : |t| ≤ κ) (hy : y ∈ Icc (0:ℝ) 3) :
    |chart d (r,t,y) - chart d (r,0,0)| ≤ K*|t| := by
  have hz : |(0:ℝ)| ≤ κ := abs_zero.trans_le ((abs_nonneg _).trans ht)
  have he := h.lip _ (box_mem hr ht hy) _ (box_mem hr hz hy)
  rwa [fixed,middle_dist,sub_zero] at he

theorem Uniform.quadratic (h : Uniform d κ K) (hr : r ∈ Icc (0:ℝ) 2)
    (ht : |t| ≤ κ) (hy : y ∈ Icc (0:ℝ) 3) :
    |chart d (r,t,y) + chart d (r,-t,y) - 2*chart d (r,0,0)| ≤ 2*K*|t|^2 := by
  let F := fun x => chart d (r,x,y)+chart d (r,-x,y)
  let G := fun x => middle d (r,x,y)-middle d (r,-x,y)
  let I := Icc (-|t|) |t|
  have hm (x) (hx : x ∈ I) : (r,x,y) ∈ box κ ∧ (r,-x,y) ∈ box κ := by
    have hu := (abs_le.mpr hx).trans ht
    exact ⟨box_mem hr hu hy,box_mem hr ((abs_neg _).trans_le hu) hy⟩
  have hd (x) (hx : x ∈ I) : HasDerivWithinAt F (G x) I x := by
    obtain ⟨h₁,h₂⟩ := hm x hx
    have h₃ := (middle_deriv h.angle h₂ d).comp x (hasDerivAt_id' x).neg
    refine ((middle_deriv h.angle h₁ d).add h₃).hasDerivWithinAt.congr_deriv ?_
    unfold G
    rw [mul_neg_one,sub_eq_add_neg]
  have hb (x) (hx : x ∈ I) : ‖G x‖ ≤ 2*K*|t| := by
    rw [Real.norm_eq_abs]
    refine (h.slope _ (hm x hx).1 _ (hm x hx).2).trans ?_
    rw [middle_dist,sub_neg_eq_add,← two_mul,abs_mul,abs_of_pos two_pos]
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mpr hx) h.pos.le]
  have hz : (0:ℝ) ∈ I := abs_le.mp (abs_zero.trans_le (abs_nonneg _))
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (convex_Icc _ _) hz (abs_le.mp (le_refl |t|))
  unfold F at he
  rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero,neg_zero,fixed,← two_mul] at he
  exact he.trans_eq (by ring)

theorem Uniform.changes (h : Uniform d κ K) (hr : r ∈ Icc (0:ℝ) 2)
    (hc : |c| ≤ κ) (hy : y ∈ Icc (0:ℝ) 3) (hz : |z r| ≤ 3*s) :
    let F := fun c => z r * chart d (r,c*z r,y)
    |F 0| ≤ 3*K*s ∧ |F c-F 0| ≤ 9*K*s^2 ∧
      |F c+F (-c)-2*F 0| ≤ 54*K*s^3 := by
  intro F
  have ht : |c*z r| ≤ κ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Radial.z_abs _)).trans hc
  have ht' : |c*z r| ≤ 3*s := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hc.trans h.angle.le)).trans hz
  have hn : |(0:ℝ)| ≤ κ := abs_zero.trans_le ((abs_nonneg _).trans ht)
  have hs := (abs_nonneg _).trans hz
  simp only [F,zero_mul,fixed,neg_mul]
  refine ⟨?_,?_,?_⟩
  · rw [abs_mul,← fixed d r y]
    exact (mul_le_mul hz (h.norm _ (box_mem hr hn hy)) (abs_nonneg _) hs).trans_eq (by ring)
  · rw [← mul_sub,abs_mul]
    exact (mul_le_mul hz ((h.linear hr ht hy).trans (mul_le_mul_of_nonneg_left ht' h.pos.le))
      (abs_nonneg _) hs).trans_eq (by ring)
  rw [← mul_add,mul_left_comm (2:ℝ) (z r),← mul_sub,abs_mul]
  exact (mul_le_mul hz ((h.quadratic hr ht hy).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) ht' 2) (mul_nonneg zero_le_two h.pos.le)))
      (abs_nonneg _) hs).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Seam
end
