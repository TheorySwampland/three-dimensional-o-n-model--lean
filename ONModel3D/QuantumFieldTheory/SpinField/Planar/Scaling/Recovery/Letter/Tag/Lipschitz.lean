module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Letter.Rule
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Lipschitz bounds on the sum of all probability errors.
The cost of the two sine tags does not depend on the number
of original letters. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Tag

open MeasureTheory Layer.Match
open UniqueCFT.Report (Law)
open Quantize (Plan)

variable {A I : Type} [Fintype A] [Fintype I] (e : Gain) (t : ℝ)

theorem Gain.coin_dist (x y : ℝ) :
    Draw.variation (e.coin (t*x)) (e.coin (t*y)) ≤ e.val * |t| * |y-x| := by
  have h (b : Bool) :
      |(e.coin (t*x)).mass b - (e.coin (t*y)).mass b| ≤ e.val * |t| * |y-x| / 2 := by
    simp only [coin,← sub_div,add_sub_add_left_eq_sub,← mul_sub,abs_div,abs_mul,abs_sign,
      one_mul,abs_of_pos e.pos,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    rw [mul_assoc e.val]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ e.pos.le) zero_le_two
    refine (Real.abs_sin_sub_sin_le _ _).trans_eq ?_
    rw [← mul_sub,abs_mul,abs_sub_comm x y]
  rw [Draw.variation,Fintype.sum_bool]
  exact (add_le_add (h _) (h _)).trans_eq (add_halves _)

theorem Gain.law_stable : Draw.Stable (e.law t) (2 * (e.val * |t|)) := by
  have hp := e.pos
  refine ⟨by positivity,fun x y => ?_⟩
  refine (Change.array_le (fun j => e.coin (t*x j)) (fun j => e.coin (t*y j))).trans ?_
  have h (j : Fin 2) := (e.coin_dist t (x j) (y j)).trans (mul_le_mul_of_nonneg_left
    ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (y-x) j)) (by positivity))
  rw [Fin.sum_univ_two,two_mul,add_mul]
  exact add_le_add (h _) (h _)

theorem Gain.mix_dist (b p q : Law A) :
    Draw.variation (e.mix b p) (e.mix b q) ≤ Draw.variation p q := by
  refine Finset.sum_le_sum fun a _ => ?_
  simp only [mix,add_sub_add_right_eq_sub,← mul_sub,abs_mul,
    abs_of_nonneg (show 0 ≤ 1-e.val by linarith only [e.lt])]
  exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ e.pos.le)

theorem channel_stable {R : Vector I → Law A} {K : ℝ} (h : Draw.Stable R K) :
    Draw.Stable (channel e R t) (K + 2 * (e.val * |t|)) := by
  have hh := e.law_stable t
  refine ⟨add_nonneg h.nonneg hh.nonneg,fun x y => ?_⟩
  have hs : ‖source y - source x‖ ≤ ‖y-x‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm (y-x) (some i.1,i.2)
  have he : ‖extra y - extra x‖ ≤ ‖y-x‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm (y-x) (none,i)
  rw [add_mul]
  refine (distance_pair _ _ _ _).trans (add_le_add ?_ ?_)
  · exact ((e.mix_dist _ _ _).trans (h.bound _ _)).trans
      (mul_le_mul_of_nonneg_left hs h.nonneg)
  exact (hh.bound _ _).trans (mul_le_mul_of_nonneg_left he hh.nonneg)

theorem bump_stable {q : ℕ} {m : ℝ} {H : Type} [Fintype H] [MeasurableSpace H]
    [MeasurableSingletonClass H] (P : Plan H (volume : Measure (Piece.Heights q)))
    (r : ℕ) (hm : 0 < m) :
    Draw.Stable (Bump.channel P r m)
      (Piece.slope q r m * ‖Bump.factor (Bump.radius q r)‖) := by
  have hp := Piece.slope_pos q r hm
  refine ⟨by positivity,fun x y => ?_⟩
  refine (Piece.rule_le P hm _ _).trans_eq ?_
  rw [← smul_sub,norm_smul,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Tag
