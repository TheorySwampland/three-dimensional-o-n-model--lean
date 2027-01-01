module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Shoulder.Meridian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At either extremity the polar cap bends above the
signed ordinary cap. All curvatures are uniformly bounded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder

open Real Set Biarc
open Tip (bend)
open Terminal (sign)
open Bow.Fan (Data)

variable {θ d r t s : ℝ}

theorem bounded_bend (ht : t ∈ Icc (2/5:ℝ) (3/5)) :
    0 < sin t ∧ |bend t| ≤ 4 := by
  have hp : 0 ≤ t := by linarith only [ht.1]
  have hs : 1/4 ≤ sin t := by
    linarith only [ht.1,sin_ge_sub_cube hp,pow_le_pow_left₀ hp ht.2 3]
  have hi : 0 < sin t := by linarith only [hs]
  refine ⟨hi,?_⟩
  rw [bend,abs_div,abs_neg,abs_of_pos hi,div_le_iff₀ hi]
  linarith only [abs_cos_le_one t,hs]

theorem bend_order (hs : s ∈ Icc (2/5:ℝ) (3/5)) (ht : t ∈ Icc (2/5:ℝ) (3/5))
    (he : s ≤ t) : bend s ≤ bend t := by
  have hh := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr he)
    (show t-s ≤ π by linarith only [ht.2,hs.1,pi_gt_three])
  rw [sin_sub] at hh
  rw [bend,bend,div_le_div_iff₀ (bounded_bend hs).1 (bounded_bend ht).1]
  linarith only [hh]

theorem widths_bound (h : Data θ d r) (e : Bool) :
    r ∈ Icc (2/5:ℝ) (3/5) ∧ r+sign e d ∈ Icc (2/5:ℝ) (3/5) := by
  cases e <;> simp only [mem_Icc,Terminal.sign,Bool.false_eq_true,ite_false,ite_true] <;>
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [h.radius.1,h.radius.2,h.turn.1,h.turn.2]

theorem bends (h : Data θ d r) (e : Bool) :
    sign e (bend r) ≤ sign e (bend (r+sign e d)) ∧
    |sign e (bend r)| ≤ 4 ∧ |sign e (bend (r+sign e d))| ≤ 4 := by
  obtain ⟨ha,hb⟩ := widths_bound h e
  have hi (v : ℝ) : |sign e v| = |v| := by cases e <;> simp [Terminal.sign]
  rw [hi,hi]
  refine ⟨?_,(bounded_bend ha).2,(bounded_bend hb).2⟩
  cases e
  · exact neg_le_neg (bend_order hb ha (add_le_of_nonpos_right (neg_nonpos.mpr h.turn.1.le)))
  exact bend_order ha hb (le_add_of_nonneg_right h.turn.1.le)

theorem right_score (h : Data θ d r) (e : Bool) (b : ℝ) (y : Space) :
    (meridian e d r b).score (sign e (bend r)) y =
      sign e ((Tip.altitude d b y-cos r)/sin r) := by
  have hp := Latitude.widths_sin h.radius
  have hi : sin (sign e r) ≠ 0 := by cases e <;> simp [Terminal.sign,hp.ne']
  have he := Tip.seam_right (show (1:ℝ)^2 = 1 by norm_num) d (sign e r) b y hi
  rw [one_mul] at he
  unfold meridian
  cases e <;> simpa only [Terminal.sign,Bool.false_eq_true,ite_false,ite_true,bend,cos_neg,sin_neg,div_neg,neg_div,neg_neg] using he

theorem polar_score (h : Data θ d r) (e : Bool) (b : ℝ) (y : Space) :
    (meridian e d r b).score (sign e (bend (r+sign e d))) y =
      sign e ((y 0-cos (r+sign e d))/sin (r+sign e d)) := by
  have hp := (bounded_bend (widths_bound h e).2).1
  have hh : d+sign e r = sign e (r+sign e d) := by
    cases e <;> simp only [Terminal.sign,Bool.false_eq_true,ite_false,ite_true] <;> ring
  have hi : sin (d+sign e r) ≠ 0 := by
    rw [hh]
    cases e <;> simp only [Terminal.sign,Bool.false_eq_true,ite_false,ite_true,sin_neg,
      neg_ne_zero] at hp ⊢ <;> exact hp.ne'
  have he := Tip.seam_left (show (1:ℝ)^2 = 1 by norm_num) (d+sign e r) b y hi
  rw [one_mul,one_mul] at he
  unfold meridian
  rw [hh] at he ⊢
  cases e <;> simpa only [Terminal.sign,Bool.false_eq_true,ite_false,ite_true,bend,cos_neg,sin_neg,div_neg,neg_div,neg_neg] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder
end
