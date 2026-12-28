module

public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Angle
import Mathlib.Tactic

/-! For two nearby total fields the log ratio of spherical weights is uniformly Lipschitz in the squared radius away from zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial

open MeasureTheory Finset
open scoped InnerProductSpace

open Shape (Phi Phi_pos log_Phi_le)

namespace Angle

variable {N : ℕ+} {H K x y m C : ℝ}

def delta (N : ℕ+) (H K x : ℝ) := Real.log (Phi N (K*x)) - Real.log (Phi N (H*x))

def weight (N : ℕ+) (H K x y : ℝ) := Real.exp (delta N H K y - delta N H K x)

theorem weight_pos (N : ℕ+) (H K x y : ℝ) : 0 < weight N H K x y := Real.exp_pos _

theorem absolute (N : ℕ+) (x y : ℝ) :
    |Real.log (Phi N x) - Real.log (Phi N y)| ≤ |x-y| :=
  abs_sub_le_iff.mpr ⟨log_Phi_le N x y, (log_Phi_le N y x).trans_eq (abs_sub_comm _ _)⟩

theorem change_le (N : ℕ+) (H K : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    |delta N H K x| ≤ |K-H| := by
  refine (absolute _ _ _).trans ?_
  rw [← sub_mul, abs_mul, abs_of_nonneg hx]
  exact mul_le_of_le_one_right (abs_nonneg _) hx'

theorem change_sub (N : ℕ+) (H K x y : ℝ) :
    |delta N H K y - delta N H K x| ≤ (|K| + |H|) * |y-x| := by
  rw [delta,delta, sub_sub_sub_comm, add_mul]
  refine (abs_sub _ _).trans (add_le_add ((absolute _ _ _).trans_eq ?_)
    ((absolute _ _ _).trans_eq ?_)) <;> rw [← mul_sub, abs_mul]

theorem change_deriv (N : ℕ+) (H K x : ℝ) :
    HasDerivAt (delta N H K) (mean N (K*x) * K - mean N (H*x) * H) x := by
  have h (a : ℝ) : HasDerivAt (fun y => Real.log (Phi N (a*y))) (mean N (a*x) * a) x :=
    (log_deriv _ _).comp x (hasDerivAt_const_mul a)
  exact (h K).sub (h H)

theorem derivative_le (hc : ∀ t : ℝ, 0 ≤ t → t * (1 - mean N t) ≤ C)
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hd : |K-H| ≤ 1) (hm : 0 < m) (hx : m/2 ≤ x) :
    |mean N (K*x) * K - mean N (H*x) * H| ≤ 1 + 2*C/m := by
  have hl (a : ℝ) (ha : 0 ≤ a) : 0 ≤ a - mean N (a*x) * a ∧ a - mean N (a*x) * a ≤ 2*C/m := by
    have hu := mul_le_mul_of_nonneg_right (abs_le.mp (bound N (a*x))).2 ha
    have hn := sub_nonneg.mpr ((show mean N (a*x) * a ≤ a by simpa using hu))
    refine ⟨hn, (le_div_iff₀ hm).mpr ?_⟩
    linarith only [hc (a*x) (mul_nonneg ha (by linarith)), mul_le_mul_of_nonneg_left hx hn]
  obtain ⟨ha,hb⟩ := hl H hH
  obtain ⟨he,hf⟩ := hl K hK
  rw [abs_le] at hd ⊢
  constructor <;> linarith

theorem uniform_change (N : ℕ+) (hm : 0 < m) :
    ∃ A : ℝ, 0 < A ∧ ∀ H K : ℝ, 0 ≤ H → 0 ≤ K → |K-H| ≤ 1 →
      ∀ x y : ℝ, m ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
        |delta N H K y - delta N H K x| ≤ A * |y^2 - x^2| := by
  obtain ⟨c,hc,h⟩ := uniform N
  let C := 1 + 2*c/m
  have hC : 0 < C := by unfold C; positivity
  refine ⟨max (C/m) (4/m^2), by positivity, fun H K hH hK hd x y hx hx' hy hy' => ?_⟩

  rw [sq_sub_sq, abs_mul, abs_of_nonneg (by linarith : 0 ≤ y+x), mul_comm (y+x)]
  rcases le_total (m/2) y with hy2 | hy2
  · have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := delta N H K) (f' := fun z => mean N (K*z) * K - mean N (H*z) * H)
      (C := C) (fun z _ => (change_deriv N H K z).hasDerivWithinAt)
      (fun z hz => derivative_le h hH hK hd hm hz) (convex_Ici (m/2))
      (show x ∈ Set.Ici (m/2) from by change m/2 ≤ x; linarith)
      (show y ∈ Set.Ici (m/2) from hy2)
    simp only [Real.norm_eq_abs] at hh
    rw [← mul_assoc, mul_right_comm]
    exact hh.trans (mul_le_mul_of_nonneg_right
      ((div_le_iff₀ hm).mp (le_max_left (C/m) (4/m^2)) |>.trans
        (mul_le_mul_of_nonneg_left (by linarith : m ≤ y+x) (by positivity))) (abs_nonneg _))
  · have hl : 2 ≤ (4/m^2) * (|y-x| * (y+x)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      rw [abs_of_nonpos (by linarith : y-x ≤ 0)]
      nlinarith
    refine (abs_sub _ _).trans ((add_le_add (change_le N H K hy hy')
      (change_le N H K (by linarith : 0 ≤ x) hx')).trans ?_)
    exact (show |K-H| + |K-H| ≤ 2 by linarith).trans (hl.trans
      (mul_le_mul_of_nonneg_right (le_max_right (C/m) (4/m^2)) (mul_nonneg (abs_nonneg (y-x)) (by linarith : 0 ≤ y+x))))

end Angle


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial
end
