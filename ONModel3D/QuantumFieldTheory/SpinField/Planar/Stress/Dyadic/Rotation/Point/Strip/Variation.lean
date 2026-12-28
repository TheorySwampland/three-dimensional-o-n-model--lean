module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Strip.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Strip.Approximation
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Algebra.Order.Round

/-!
# Chordal control of the angular slices

One local analytic model suffices at every point of the smaller
height interval. This argument charges the seam error only twice.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Filter Set Metric
open scoped Topology

namespace Harmonic

open Complex (I)

variable {F : ℂ → ℂ} {b H w D ε : ℝ}

theorem wave_periodic (k : ℤ) : Function.Periodic (wave k) period := by
  intro x
  have he := wave_translate k (x+period) period
  rwa [add_sub_cancel_right, wave_period, mul_one, eq_comm] at he

private theorem chord {u : ℝ} (hu : |u| ≤ period/2) :
    |u| ≤ ‖wave 1 u - 1‖ := by
  have he : 4 * ((1 : ℤ) : ℂ) * u * I = I * ((4*u : ℝ) : ℂ) := by push_cast; ring
  rw [wave, he, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (zero_lt_two : (0 : ℝ) < 2), show 4 * u / 2 = 2*u by ring]
  have hs : |2*u| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
    unfold period at hu
    linarith only [hu]
  have hd := Real.mul_abs_le_abs_sin hs
  rw [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] at hd
  have hp : 1/2 ≤ 2 / Real.pi := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) Real.pi_pos]
    linarith only [Real.pi_lt_four]
  linarith only [hd, mul_le_mul_of_nonneg_right hp (abs_nonneg u), abs_nonneg u]

private theorem horizontal_dist (x t b : ℝ) :
    dist (coord t b) (coord x b) = |t-x| := by
  rw [dist_eq_norm, coord, coord, add_sub_add_right_eq_sub, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]

theorem Charts.horizontal_bound (hc : Charts F H w ε) (hw : 0 < w) (hw' : w ≤ H)
    (hb : |b| ≤ H) (hε : 0 ≤ ε) (hD : 0 ≤ D)
    (hm : ∀ s, |s| ≤ 2*H → ∀ x, ‖row F s x‖ ≤ D) (x t : ℝ) :
    ‖row F b t - row F b x‖ ≤ 2 * (D + ε) / w * |t-x| + 2*ε := by
  have hv : |b| ≤ 2*H := by linarith only [hw, hw', hb]
  rcases lt_or_ge |t-x| w with ht | ht
  case inr =>
    have he := (norm_sub_le _ _).trans (add_le_add (hm b hv t) (hm b hv x))
    have hp := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2 * (D + ε) / w by positivity)
    rw [div_mul_cancel₀ _ hw.ne'] at hp
    exact he.trans (by linarith only [hp, hε])
  obtain ⟨g, hgd, hge⟩ := hc.near x
  have hc' : ‖g (coord x b)‖ ≤ D + ε := by
    refine (norm_le_norm_sub_add _ (F (coord x b))).trans ?_
    rw [norm_sub_rev, add_comm D]
    exact add_le_add (hge x (by simpa using hw.le) b hv) (hm b hv x)
  have hmap : MapsTo g (ball (coord x b) w) (closedBall (g (coord x b)) (2 * (D+ε))) := by
    intro z hz
    have hu : |z.re-x| ≤ w := by
      have hi := (Complex.abs_re_le_norm (z - coord x b)).trans
        ((dist_eq_norm z (coord x b)).ge.trans (mem_ball.mp hz).le)
      simpa [coord] using hi
    have hi : |z.im-b| ≤ w := by
      have hi := (Complex.abs_im_le_norm (z - coord x b)).trans
        ((dist_eq_norm z (coord x b)).ge.trans (mem_ball.mp hz).le)
      simpa [coord] using hi
    have hs : |z.im| ≤ 2*H := by
      linarith only [abs_sub_abs_le_abs_sub z.im b, hi, hb, hw']
    have hg : ‖g z‖ ≤ D + ε := by
      have he : coord z.re z.im = z := Complex.re_add_im z
      rw [← he]
      refine (norm_le_norm_sub_add _ (F (coord z.re z.im))).trans ?_
      rw [norm_sub_rev, add_comm D]
      exact add_le_add (hge _ hu _ hs) (hm _ hs _)
    rw [mem_closedBall, dist_eq_norm, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add hg hc')
  have hl := Complex.dist_le_div_mul_dist_of_mapsTo_ball hgd.differentiableOn hmap
    (show coord t b ∈ ball (coord x b) w by rwa [mem_ball, horizontal_dist])
  rw [horizontal_dist, dist_eq_norm] at hl
  have he := hge x (by simpa using hw.le) b hv
  rw [norm_sub_rev] at he
  refine (norm_sub_le_norm_sub_add_norm_sub _ (g (coord t b)) _).trans ?_
  exact (add_le_add (hge _ ht.le _ hv)
    ((norm_sub_le_norm_sub_add_norm_sub _ (g (coord x b)) _).trans
      (add_le_add hl he))).trans_eq (by ring)

theorem Charts.variation (hc : Charts F H w ε) (hw : 0 < w) (hw' : w ≤ H)
    (hb : |b| ≤ H) (hε : 0 ≤ ε) (hD : 0 ≤ D)
    (hm : ∀ s, |s| ≤ 2*H → ∀ x, ‖row F s x‖ ≤ D) :
    Variation (row F b) (2 * (D+ε) / w) (2 * ε) := by
  intro x t
  let k := round ((t-x)/period)
  have hu : |t - k • period - x| ≤ period/2 := by
    have he : t - k • period - x = ((t-x)/period - k) * period := by
      rw [zsmul_eq_mul, sub_mul, div_mul_cancel₀ _ period_pos.ne']
      ring
    rw [he, abs_mul, abs_of_pos period_pos]
    exact (mul_le_mul_of_nonneg_right (abs_sub_round _) period_pos.le).trans_eq (by ring)
  have hh := chord hu
  rw [sub_right_comm t, (wave_periodic 1).sub_zsmul_eq k] at hh
  have hl := hc.horizontal_bound hw hw' hb hε hD hm x (t - k • period)
  rw [(hc.periodic b).sub_zsmul_eq k, sub_right_comm t] at hl
  exact hl.trans (add_le_add (mul_le_mul_of_nonneg_left hh (by positivity)) le_rfl)

end Harmonic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
