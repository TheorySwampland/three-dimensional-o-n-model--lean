module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Transverse.Align
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A chord on one semicircle is controlled by the horizontal
projection. Away from the endpoints this estimate is linear. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Clearance

open Set Metric Transverse
open scoped ComplexConjugate Topology Classical

variable {p q c x y z u v : ℂ} {r s t d ρ ε a K R : ℝ}

private theorem difference (hu : ‖u‖ = K) (hv : ‖v‖ = K) (hs : 0 ≤ u.im*v.im) :
    |u.re-v.re| ≤ 2*K ∧ |u.im-v.im| ≤ |u.im+v.im| ∧
    |u.im-v.im| * |u.im+v.im| ≤ 2*K*|u.re-v.re| := by
  have hr := (Complex.abs_re_le_norm u).trans_eq hu
  have ht := (Complex.abs_re_le_norm v).trans_eq hv
  have he : u.im^2-v.im^2 = -(u.re^2-v.re^2) := by
    have h := congrArg (fun l : ℝ => l^2) (hu.trans hv.symm)
    simp only [Complex.sq_norm,Complex.normSq_apply] at h
    linarith only [h]
  refine ⟨abs_le.mpr ?_,?_,?_⟩
  · constructor <;> linarith only [abs_le.mp hr,abs_le.mp ht]
  · apply (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
    rw [sq_abs,sq_abs]
    linarith only [hs]
  rw [mul_comm,← abs_mul,← sq_sub_sq,he,abs_neg,sq_sub_sq,abs_mul]
  exact mul_le_mul_of_nonneg_right ((abs_add_le ..).trans
    ((add_le_add hr ht).trans_eq (two_mul K).symm)) (abs_nonneg _)

theorem chord (hu : ‖u‖ = K) (hv : ‖v‖ = K) (hs : 0 ≤ u.im*v.im) :
    dist u v ^ 2 ≤ 4*K*|u.re-v.re| ∧
    dist u v * |v.im| ≤ 3*K*|u.re-v.re| := by
  obtain ⟨h₁,h₂,h₃⟩ := difference hu hv hs
  constructor
  · have hr := mul_le_mul_of_nonneg_right h₁ (abs_nonneg (u.re-v.re))
    have ht := (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)).trans h₃
    rw [← sq,sq_abs] at hr ht
    rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
    linarith only [hr,ht]
  have hi : |v.im| ≤ |u.im+v.im| := by
    apply (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
    rw [sq_abs,sq_abs]
    linarith only [hs,sq_nonneg u.im]
  rw [dist_eq_norm]
  refine (mul_le_mul_of_nonneg_right (Complex.norm_le_abs_re_add_abs_im _) (abs_nonneg _)).trans ?_
  rw [Complex.sub_re,Complex.sub_im,add_mul]
  linarith only [mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm v).trans_eq hv)
    (abs_nonneg (u.re-v.re)),(mul_le_mul_of_nonneg_left hi (abs_nonneg _)).trans h₃]

def side (p q x : ℂ) : Bool := decide (0 ≤ (align p q x).im)

theorem same (h : side p q x = side p q z) :
    0 ≤ (align p q x).im * (align p q z).im := by
  unfold side at h
  by_cases hx : 0 ≤ (align p q x).im
  · exact mul_nonneg hx (of_decide_eq_true (h.symm.trans (decide_eq_true hx)))
  have hz : ¬ 0 ≤ (align p q z).im := of_decide_eq_false (h.symm.trans (decide_eq_false hx))
  exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hx) (le_of_not_ge hz)

theorem chords (hx : dist x p = r) (hz : dist z p = r) (hp : p ≠ q)
    (hs : side p q x = side p q z) :
    dist x z ^ 2 * dist p q ≤ 2*r*|dist x q ^ 2 - dist z q ^ 2| ∧
    dist x z * |(align p q z).im| ≤ 2*r*|dist x q ^ 2 - dist z q ^ 2| := by
  have hu : ‖align p q x‖ = r*dist q p := by rw [align_norm,hx]
  have hv : ‖align p q z‖ = r*dist q p := by rw [align_norm,hz]
  have he : 2*((align p q x).re - (align p q z).re) = -(dist x q^2-dist z q^2) := by
    have h := align_re p q x
    have k := align_re p q z
    rw [hx] at h
    rw [hz] at k
    linarith only [h,k]
  obtain ⟨ha,hb⟩ := chord hu hv (same hs)
  rw [align_dist] at ha hb
  rw [dist_comm p q,← abs_neg (dist x q ^ 2 - dist z q ^ 2),← he,abs_mul,abs_of_pos two_pos]
  have ht := mul_nonneg (norm_nonneg (align p q x)) (abs_nonneg ((align p q x).re - (align p q z).re))
  rw [hu] at ht
  constructor <;> apply (mul_le_mul_iff_left₀ (dist_pos.mpr hp.symm)).mp <;>
    linarith only [ha,hb,ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Clearance
