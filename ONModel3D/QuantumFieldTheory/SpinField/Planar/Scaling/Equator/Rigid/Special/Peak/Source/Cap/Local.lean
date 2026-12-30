module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cap.Uniform
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A bounded smooth test has a uniform chordal Lipschitz bound
when the center varies in a neighborhood of a given chart point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cap

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

variable {b : Point 2 → ℝ} {B : ℝ}

private theorem local_radius (hb : ContDiff ℝ 1 b) (hB : ∀ q, |b q| ≤ B) (z : Point 2) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ y in 𝓝 z, ∀ q, |b q - b y| ≤ L * radius (y - q) ∧ |b q - b y| ≤ L := by
  obtain ⟨K, s, hs, hk⟩ := (hb.contDiffAt (x := z)).exists_lipschitzOnWith
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp hs
  let L : ℝ := max K (max (2 * B) (2 * B / (r/2)))
  have h₀ : (K : ℝ) ≤ L := le_max_left _ _
  have h₁ : 2 * B ≤ L := (le_max_left ..).trans (le_max_right ..)
  have h₂ : 2 * B / (r/2) ≤ L := (le_max_right ..).trans (le_max_right ..)
  have hL := K.coe_nonneg.trans h₀
  refine ⟨L, hL, ?_⟩
  filter_upwards [Metric.ball_mem_nhds z (half_pos hr)] with y hy q
  have hd : |b q - b y| ≤ 2 * B :=
    (abs_sub _ _).trans ((add_le_add (hB q) (hB y)).trans_eq (two_mul B).symm)
  refine ⟨?_, hd.trans h₁⟩
  have hq : dist y q ≤ radius (y - q) := by rw [dist_eq_norm]; exact Collision.norm_le_radius _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hq hL)
  by_cases he : dist y q < r / 2
  · have hy' : dist y z < r / 2 := hy
    have hu : dist q z < r := by
      rw [dist_comm] at he
      exact (dist_triangle q y z).trans_lt (by linarith only [hy', he])
    rw [← Real.dist_eq, dist_comm (b q)]
    exact (hk.dist_le_mul _ (h (hy'.trans (half_lt_self hr))) _ (h hu)).trans
      (mul_le_mul_of_nonneg_right h₀ dist_nonneg)
  exact hd.trans (((div_le_iff₀ (half_pos hr)).mp h₂).trans
    (mul_le_mul_of_nonneg_left (not_lt.mp he) hL))

private theorem convert_bound {a L : ℝ} {y q : Point 2}
    (ha : 0 ≤ a) (h : a ≤ L * radius (y - q)) (hL : a ≤ L) :
    a ≤ 2 * L * (1 + quadratic y) * √(chord y q) := by
  have hr : radius q ≤ radius y + radius (y - q) := by
    simp only [← Stress.Geometry.interaction_radius, Collision.radius_eq_length,
      NonGaussian.Harmonic.Magnetic.length, WithLp.toLp_sub]
    exact norm_le_norm_add_norm_sub ..
  have hu : 1 + quadratic q ≤ 2 * (1 + quadratic y) + radius (y - q) ^ 2 / 2 := by
    unfold quadratic
    linarith only [pow_le_pow_left₀ (show 0 ≤ radius q from Real.sqrt_nonneg _) hr 2, sq_nonneg (radius y - radius (y - q))]
  have hv : 0 < 1 + quadratic y := add_pos_of_pos_of_nonneg one_pos (quadratic_nonneg y)
  have hw : 0 < 1 + quadratic q := add_pos_of_pos_of_nonneg one_pos (quadratic_nonneg q)
  have hl := ha.trans hL
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (chord_mem _ _).1]
  change _ ≤ _ * (radius (y - q) ^ 2 / ((1 + quadratic y) * (1 + quadratic q)))
  rw [← mul_div_assoc, le_div_iff₀ (mul_pos hv hw)]
  have ht := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h 2) hv.le
  have hk := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hL 2) (sq_nonneg (radius (y - q)))
  have hn := mul_nonneg (sq_nonneg (L * radius (y - q))) (quadratic_nonneg y)
  have hd : a^2 * (1 + quadratic q) ≤ 4 * L^2 * (1 + quadratic y) * radius (y-q)^2 := by
    linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg a), ht, hk, hn, sq_nonneg (L * radius (y-q))]
  linarith only [mul_le_mul_of_nonneg_right hd hv.le]

theorem local_chord (hb : ContDiff ℝ 1 b) (hB : ∀ q, |b q| ≤ B) (z : Point 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 z, ∀ q, |b q - b y| ≤ C * √(chord y q) := by
  obtain ⟨L, hL, hh⟩ := local_radius hb hB z
  have hz := quadratic_nonneg z
  have hc : Continuous quadratic := smooth_radius.continuous.div_const 4
  refine ⟨2 * L * (2 + quadratic z), by positivity, ?_⟩
  filter_upwards [hh, hc.continuousAt.eventually
    (Iio_mem_nhds (lt_add_one (quadratic z)))] with y hy hy' q
  exact (convert_bound (abs_nonneg _) (hy q).1 (hy q).2).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith only [show quadratic y < quadratic z + 1 from hy'])
      (by positivity)) (Real.sqrt_nonneg _))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cap
end
