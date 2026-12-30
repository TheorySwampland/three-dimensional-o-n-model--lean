module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Axis.Point
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On the axial circle a radial error controls the vertical
error directly. The horizontal estimate follows by subtracting
the squares and using the separation of the two branches. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Axis.Band

open Metric Real

variable {a d r u v : ℝ} {z : ℂ}

private theorem squares (hu : |u| ≤ d) (hv : |v| ≤ d) :
    |u^2-v^2| ≤ 2*d*|u-v| := by
  rw [sq_sub_sq,abs_mul]
  exact mul_le_mul_of_nonneg_right
    ((abs_add_le ..).trans (by linarith only [hu,hv])) (abs_nonneg _)

variable (h : Band a d)
include h

theorem vertical (hr : 0 ≤ r) (hd : r ≤ d) :
    |height a r - height a (level d)| ≤ |r - level d| := by
  have hu : |a| * (r+level d) ≤ 2 := by
    linarith only [h.product,mul_le_mul_of_nonneg_left hd (abs_nonneg a),
      mul_le_mul_of_nonneg_left h.upper (abs_nonneg a)]
  rw [show height a r - height a (level d) =
    (-a*(r+level d)/2)*(r-level d) by unfold height; ring,abs_mul]
  apply mul_le_of_le_one_left (abs_nonneg _)
  rw [abs_div,abs_mul,abs_neg,
    show |r + level d| = r + level d from abs_of_nonneg (add_nonneg hr h.positive.le),
    show |(2:ℝ)| = 2 from abs_of_pos two_pos]
  linarith only [hu]

theorem horizontal (hr : ‖z‖ ≤ d) (hy : z.im = height a ‖z‖) :
    abs (|z.re| - base a (level d)) ≤ 16*|‖z‖-level d| := by
  have hv := h.vertical (norm_nonneg z) hr
  rw [← hy] at hv
  have h₁ : |‖z‖^2-(level d)^2| ≤ 2*d*|‖z‖-level d| :=
    squares ((abs_of_nonneg (norm_nonneg z)).le.trans hr)
      ((abs_of_pos h.positive).le.trans h.upper)
  have h₂ : |z.im^2-(height a (level d))^2| ≤ 2*d*|‖z‖-level d| :=
    (squares ((Complex.abs_im_le_norm z).trans hr)
      (h.low.trans (by linarith only [h.size,h.upper]))).trans
      (mul_le_mul_of_nonneg_left hv (mul_nonneg zero_le_two h.size.le))
  have h₃ := abs_sub_le (‖z‖^2-(level d)^2) 0 (z.im^2-(height a (level d))^2)
  rw [sub_zero,zero_sub,abs_neg,show ‖z‖^2-(level d)^2 - (z.im^2-(height a (level d))^2) =
    |z.re|^2 - (base a (level d))^2 by rw [← square,h.base_sq]; ring,
    sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (abs_nonneg z.re)
      (show 0 ≤ base a (level d) from sqrt_nonneg _))] at h₃
  apply le_of_mul_le_mul_left _ h.size
  have hb : d/4 ≤ |z.re| + base a (level d) :=
    h.base_lower.trans (le_add_of_nonneg_left (abs_nonneg _))
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_right hb (abs_nonneg (|z.re| - base a (level d)))]

omit h in
private theorem choose_point (z : ℂ) (a r : ℝ) : ∃ p ∈ points a r,
    |z.re-p.re| = abs (|z.re| - base a r) ∧ p.im = height a r := by
  rcases le_total 0 z.re with he|he
  · refine ⟨⟨base a r,height a r⟩,Finset.mem_insert_self ..,?_,rfl⟩
    rw [show |z.re| = z.re from abs_of_nonneg he]
  refine ⟨⟨-base a r,height a r⟩,Finset.mem_insert_of_mem (Finset.mem_singleton_self _),?_,rfl⟩
  rw [show |z.re| = -z.re from abs_of_nonpos he]
  change |z.re - -base a r| = _
  rw [show -z.re - base a r = -(z.re - -base a r) by ring,abs_neg]

theorem near (hz : z.im = height a ‖z‖) (hh : |dist z 0-level d| < d/10) :
    ∃ p ∈ points a (level d), dist z p ≤ 20 * |dist z 0-level d| := by
  rw [dist_zero_right] at hh ⊢
  have hd : ‖z‖ ≤ d := by linarith only [(abs_lt.mp hh).2,h.mid.2,h.size]
  have hv := h.vertical (norm_nonneg z) hd
  rw [← hz] at hv
  obtain ⟨p,hp,hr,hi⟩ := choose_point z a (level d)
  refine ⟨p,hp,?_⟩
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im,hr,hi]
  linarith only [h.horizontal hd hz,hv,abs_nonneg (‖z‖-level d)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Axis.Band
