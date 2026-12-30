module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Transverse.Align
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quantitative inversion of the two distance coordinates off the
line of centers. Choose the point whose second coordinate has the
same sign as the test point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Transverse

open Set Metric
open scoped Topology ComplexConjugate

variable {N S T : Set ℂ} {p q c x y z u v : ℂ} {r s t d ρ ε C : ℝ}

variable {g K : ℝ}

def slope (d K b : ℝ) := 1/2 + (d^2+K)/|b|

theorem slope_pos (d b : ℝ) (hk : 0 ≤ K) : 0 < slope d K b := by
  unfold slope
  positivity

private theorem vertical (he : 2*(u.re-v.re) = g)
    (hn : ‖u‖^2-‖v‖^2 = d^2*g) (hu : ‖u‖ ≤ K) (hv : ‖v‖ ≤ K) :
    |u.im^2-v.im^2| ≤ (d^2+K)*|g| := by
  have hr : |u.re-v.re| = |g|/2 := by
    rw [← he,abs_mul,show |(2:ℝ)| = 2 from abs_of_pos two_pos]
    ring
  have ht : |u.re+v.re| ≤ K+K := (abs_add_le ..).trans
    (add_le_add ((Complex.abs_re_le_norm u).trans hu) ((Complex.abs_re_le_norm v).trans hv))
  have hs : u.im^2-v.im^2 = d^2*g - (u.re-v.re)*(u.re+v.re) := by
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply] at hn
    linarith only [hn]
  rw [hs]
  refine (show |d^2*g - (u.re-v.re)*(u.re+v.re)| ≤ |d^2*g| + |(u.re-v.re)*(u.re+v.re)| from
    by simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (d^2*g) 0 ((u.re-v.re)*(u.re+v.re))).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg d),hr]
  linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ |g|/2 by positivity)]

private theorem same_side (hd : v.im ≠ 0) (he : 2*(u.re-v.re) = g)
    (hn : ‖u‖^2-‖v‖^2 = d^2*g) (hu : ‖u‖ ≤ K) (hv : ‖v‖ ≤ K)
    (hs : 0 ≤ u.im*v.im) : dist u v ≤ slope d K v.im * |g| := by
  have hh : |v.im| ≤ |u.im+v.im| := by
    apply (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
    rw [sq_abs,sq_abs]
    linarith only [hs,sq_nonneg u.im]
  have hi : |u.im-v.im| ≤ (d^2+K)/|v.im| * |g| := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (abs_pos.mpr hd)).mpr
    refine (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans ?_
    rw [mul_comm,← abs_mul,← sq_sub_sq]
    exact vertical he hn hu hv
  have hr : |u.re-v.re| = |g|/2 := by
    rw [← he,abs_mul,show |(2:ℝ)| = 2 from abs_of_pos two_pos]
    ring
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im,hr,slope]
  linarith only [hi]

theorem inverse_bound (hd : v.im ≠ 0) (he : 2*(u.re-v.re) = g)
    (hn : ‖u‖^2-‖v‖^2 = d^2*g) (hu : ‖u‖ ≤ K) (hv : ‖v‖ ≤ K) :
    ∃ w : ℂ, (w = v ∨ w = conj v) ∧ dist u w ≤ slope d K v.im * |g| := by
  rcases le_total 0 (u.im*v.im) with h|h
  · exact ⟨v,.inl rfl,same_side hd he hn hu hv h⟩
  have hh : (conj v).im ≠ 0 := by simpa using hd
  refine ⟨conj v,.inr rfl,?_⟩
  have hi := same_side hh (u := u) (d := d) (g := g) (by simpa using he)
    (by simpa using hn) hu (by simpa using hv) (by simpa using h)
  simpa only [slope,Complex.conj_im,abs_neg] using hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Transverse
