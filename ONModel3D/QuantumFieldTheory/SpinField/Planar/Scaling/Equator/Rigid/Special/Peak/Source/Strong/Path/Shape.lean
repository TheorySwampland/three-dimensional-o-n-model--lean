module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Factor
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! On the centered chart, intensity is a scalar function of
the quadratic radius. Its derivative is bounded on the entire
positive ray, uniformly in the dimension interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (cut cut_mem cut_zero cut_one cut_smooth cut_compact PositiveSource)
open Expansion (affine)
open scoped Topology Classical

namespace Centered

variable {d L R D t : ℝ} {n k : ℕ} {x y : Point 2}

def scalar (d q : ℝ) := exp (-d * log (1+q))

theorem scalar_le (hd : d ∈ Icc 2 3) {q : ℝ} (hq : 0 ≤ q) : scalar d q ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hd.1])
    (log_nonneg (le_add_of_nonneg_right hq)))

theorem scalar_dist (hd : d ∈ Icc 2 3) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |scalar d a - scalar d b| ≤ 3*|a-b| := by
  let D (q : ℝ) := scalar d q * (-d * (1/(1+q)))
  have h (q : ℝ) (hq : q ∈ Ici 0) : HasDerivWithinAt (scalar d) (D q) (Ici 0) q := by
    have he : 0 < 1+q := add_pos_of_pos_of_nonneg one_pos hq
    exact (((((hasDerivAt_id' q).const_add 1).log he.ne').const_mul (-d)).exp).hasDerivWithinAt
  have he (q : ℝ) (hq : q ∈ Ici 0) : ‖D q‖ ≤ 3 := by
    have hp : 0 ≤ q := hq
    have hu : 0 < scalar d q := exp_pos _
    have hv : 0 ≤ d := by linarith only [hd.1]
    unfold D
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos hu,abs_mul,abs_neg,abs_of_nonneg hv,
      abs_of_pos (by positivity : 0 < 1/(1+q))]
    exact (mul_le_of_le_one_left (by positivity) (scalar_le hd hp)).trans
      ((mul_le_of_le_one_right hv (one_div_le_one_div_of_le one_pos
        (le_add_of_nonneg_right hp) |>.trans_eq (by norm_num))).trans hd.2)
  simpa only [Real.norm_eq_abs] using
    (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le h he hb ha

theorem shape (d L : ℝ) (x : Point 2) :
    density d L 0 x = scalar d (L⁻¹^2 * quadratic x) := by
  have he : quadratic 0 = 0 := by simp [Motion.quadratic_dot]
  rw [density,Optics.intensity,log_eq,window,he,add_zero,one_smul,sub_zero,
    Motion.base,Motion.base,he,Motion.quadratic_smul,add_zero,log_one,sub_zero]
  rfl

def drop (d L : ℝ) (x : Point 2) := L^2 * (1-density d L 0 x)

theorem drop_nonneg (hd : d ∈ Icc 2 3) (L : ℝ) (x : Point 2) : 0 ≤ drop d L x := by
  rw [drop,shape]
  exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr
    (scalar_le hd (mul_nonneg (sq_nonneg _) (quadratic_nonneg _))))

theorem drop_dist (hd : d ∈ Icc 2 3) (hL : 0 < L) (x y : Point 2) :
    |drop d L x - drop d L y| ≤ 3*|quadratic x - quadratic y| := by
  rw [drop,drop,← mul_sub,sub_sub_sub_cancel_left,abs_mul,abs_of_pos (by positivity : 0 < L^2),
    abs_sub_comm,shape,shape]
  have hq (z : Point 2) := mul_nonneg (sq_nonneg L⁻¹) (quadratic_nonneg z)
  refine (mul_le_mul_of_nonneg_left (scalar_dist hd (hq x) (hq y)) (sq_nonneg L)).trans_eq ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
  field_simp

theorem drop_le (hd : d ∈ Icc 2 3) (hL : 0 < L) (x : Point 2) :
    drop d L x ≤ 3*‖x‖^2 := by
  have he : quadratic 0 = 0 := by simp [Motion.quadratic_dot]
  have hz : drop d L 0 = 0 := by simp [drop,shape,scalar,he]
  have h := drop_dist hd hL x 0
  rw [he,hz,sub_zero,sub_zero,abs_of_nonneg (drop_nonneg hd _ _),
    abs_of_nonneg (quadratic_nonneg _)] at h
  apply h.trans
  rw [quadratic]
  linarith only [pow_le_pow_left₀ (show 0 ≤ radius x from sqrt_nonneg _)
    (Collision.Ring.radius_le_two_norm x) 2]

end Centered

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
