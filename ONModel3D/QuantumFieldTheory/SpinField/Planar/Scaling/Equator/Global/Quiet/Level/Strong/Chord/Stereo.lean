module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Chord.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Center
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Spherical distances in a neighborhood of the fixed chord.
The local inverse estimate also applies when only the spherical
neighborhood is specified at first. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Chord

open Biarc Metric Set
open scoped RealInnerProductSpace

variable {p u l r : ℝ} {y z : ℂ}

theorem distance_sq (y z : ℂ) :
    ‖stereo y - stereo z‖^2 = 16*‖y-z‖^2/((4+‖y‖^2)*(4+‖z‖^2)) := by
  have h := chord (stereo_unit z) (stereo_unit y)
  rw [show ‖stereo y - stereo z‖^2 = 2 * (1 - ⟪stereo z,stereo y⟫) by linarith only [h],
    stereo_inner,stereo_zero,stereo_one,stereo_two]
  field_simp
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  ring

theorem contract (y z : ℂ) : ‖stereo y - stereo z‖ ≤ ‖y-z‖ := by
  have hd : 16 ≤ (4+‖y‖^2)*(4+‖z‖^2) := by
    linarith only [sq_nonneg ‖y‖,sq_nonneg ‖z‖,mul_nonneg (sq_nonneg ‖y‖) (sq_nonneg ‖z‖)]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),distance_sq,
    div_le_iff₀ (by positivity : 0 < (4+‖y‖^2)*(4+‖z‖^2)),mul_comm]
  exact mul_le_mul_of_nonneg_left hd (sq_nonneg _)

theorem expand (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖y-z‖ ≤ 2*‖stereo y - stereo z‖ := by
  have hd : (4+‖y‖^2)*(4+‖z‖^2) ≤ 64 := by
    have ha : 4+‖y‖^2 ≤ 8 := by linarith only [pow_le_pow_left₀ (norm_nonneg _) hy 2]
    have hb : 4+‖z‖^2 ≤ 8 := by linarith only [pow_le_pow_left₀ (norm_nonneg _) hz 2]
    exact (mul_le_mul ha hb (by positivity) (by norm_num)).trans (by norm_num)
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2*‖stereo y - stereo z‖),
    mul_pow,distance_sq,← mul_div_assoc,le_div_iff₀ (by positivity : 0 < (4+‖y‖^2)*(4+‖z‖^2))]
  linarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg ‖y-z‖)]

theorem small_of_near (hz : ‖z‖ ≤ 1/10) (hy : ‖stereo y-stereo z‖ ≤ 1/10) :
    ‖y‖ ≤ 1 := by
  have ht := norm_sub_le_norm_sub_add_norm_sub (stereo y) (stereo z) (stereo 0)
  have hh := contract z 0
  rw [sub_zero] at hh
  have hm : ‖stereo y - stereo 0‖ ≤ 1/2 := by linarith only [ht,hh,hz,hy]
  have hn := pow_le_pow_left₀ (norm_nonneg _) hm 2
  rw [distance_sq,sub_zero,norm_zero,div_le_iff₀ (by positivity : 0 < (4+‖y‖^2)*(4+(0:ℝ)^2))] at hn
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith only [hn])

theorem near_bound (hz : ‖z‖ ≤ 1/10) (hl : l ≤ 1/10)
    (hy : ‖stereo y - stereo z‖ < l) : dist y z < 2*l := by
  have h := expand (small_of_near hz (hy.le.trans hl)) (hz.trans (by norm_num))
  rw [dist_eq_norm]
  exact h.trans_lt (mul_lt_mul_of_pos_left hy two_pos)

theorem near_mark (h : Mark p u z) (f : Frame) (hz : ‖z‖ ≤ 1/10) (hl : l ≤ 1/10) :
    (h.frame f).disk l ⊆ ball z (2*l) :=
  fun _ hy => near_bound hz hl hy

theorem contains_domain (h : Mark p u z) (f : Frame) (hz : ‖z‖ ≤ p/16) :
    closure (domain p) ⊆ (h.frame f).disk (16*p) := by
  intro y hy
  change ‖stereo y - stereo z‖ < 16*p
  exact ((contract y z).trans (norm_sub_le y z)).trans_lt
    (by linarith only [h.size.1,closure_domain hy,hz])

theorem central (h : Mark p u z) (f : Frame) (hz : ‖z‖ ≤ p/16)
    (hy : y ∈ (h.frame f).disk (16*p/1000000)) : ‖y‖ ≤ p/4 := by
  have hp := short h.size
  have hh := near_mark h f (show ‖z‖ ≤ 1/10 by linarith only [hp,hz])
    (show 16*p/1000000 ≤ 1/10 by linarith only [hp]) hy
  rw [mem_ball,dist_eq_norm] at hh
  linarith only [norm_le_norm_sub_add y z,hh,hz,h.size.1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Chord
end
