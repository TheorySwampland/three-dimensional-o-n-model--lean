module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate.Cutoff
import Mathlib.Tactic

/-! Product cutoff on one interval and its first two derivatives. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate

open Set

def phi (b d x : ℝ) : ℝ := chi (x / b) * chi ((d - x) / b)

def phiD (b d x : ℝ) : ℝ :=
  (deriv chi (x / b) * chi ((d - x) / b) - chi (x / b) * deriv chi ((d - x) / b)) / b

def phiDD (b d x : ℝ) : ℝ :=
  (deriv (deriv chi) (x / b) * chi ((d - x) / b) -
    2 * deriv chi (x / b) * deriv chi ((d - x) / b) +
    chi (x / b) * deriv (deriv chi) ((d - x) / b)) / b ^ 2

/-- Uniform first-derivative scale. Its square bounds the second derivative. -/
def scale (b : ℝ) : ℝ := 2 * bound / b

theorem hasDerivAt_phi (b d x : ℝ) : HasDerivAt (phi b d) (phiD b d x) x := by
  have h₁ := (hasDerivAt_chi (x / b)).comp x ((hasDerivAt_id' x).div_const b)
  have h₂ := (hasDerivAt_chi ((d - x) / b)).comp x
    (((hasDerivAt_id' x).const_sub d).div_const b)
  apply (h₁.mul h₂).congr_deriv
  simp only [Function.comp_apply, phiD]
  ring

theorem hasDerivAt_phiD (b d x : ℝ) : HasDerivAt (phiD b d) (phiDD b d x) x := by
  have l := (hasDerivAt_id' x).div_const b
  have r := ((hasDerivAt_id' x).const_sub d).div_const b
  have h₁ := (hasDerivAt_chi (x / b)).comp x l
  have h₂ := (hasDerivAt_chi ((d - x) / b)).comp x r
  have h₃ := (hasDerivAt_deriv_chi (x / b)).comp x l
  have h₄ := (hasDerivAt_deriv_chi ((d - x) / b)).comp x r
  apply (((h₃.mul h₂).sub (h₁.mul h₄)).div_const b).congr_deriv
  simp only [Function.comp_apply, phiDD]
  ring

theorem continuous_phi (b d : ℝ) : Continuous (phi b d) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_phi b d x).continuousAt

theorem continuous_phiD (b d : ℝ) : Continuous (phiD b d) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_phiD b d x).continuousAt

variable {b d x : ℝ}

theorem scale_pos (hb : 0 < b) : 0 < scale b := div_pos (by linarith [bound_pos]) hb

theorem two_div_le_scale (hb : 0 < b) : 2 / b ≤ scale b :=
  div_le_div_of_nonneg_right (by linarith [two_le_bound]) hb.le

theorem phi_pos (hb : 0 < b) (hx : x ∈ Ioo 0 d) : 0 < phi b d x :=
  mul_pos (chi_pos (div_pos hx.1 hb)) (chi_pos (div_pos (sub_pos.mpr hx.2) hb))

theorem phi_nonneg (hb : 0 < b) (hx : x ∈ Icc 0 d) : 0 ≤ phi b d x :=
  mul_nonneg (chi_nonneg (div_nonneg hx.1 hb.le))
    (chi_nonneg (div_nonneg (sub_nonneg.mpr hx.2) hb.le))

theorem phi_le_left (hb : 0 < b) (hx : x ∈ Icc 0 d) : phi b d x ≤ chi (x / b) :=
  mul_le_of_le_one_right (chi_nonneg (div_nonneg hx.1 hb.le)) (chi_le_one _)

theorem phi_le_right (hb : 0 < b) (hx : x ∈ Icc 0 d) : phi b d x ≤ chi ((d - x) / b) :=
  mul_le_of_le_one_left (chi_nonneg (div_nonneg (sub_nonneg.mpr hx.2) hb.le)) (chi_le_one _)

theorem phi_le_one (hb : 0 < b) (hx : x ∈ Icc 0 d) : phi b d x ≤ 1 :=
  (phi_le_left hb hx).trans (chi_le_one _)

theorem phi_eq_one (hb : 0 < b) (hl : b ≤ x) (hr : b ≤ d - x) : phi b d x = 1 := by
  rw [phi, chi_eq_one ((one_le_div hb).mpr hl), chi_eq_one ((one_le_div hb).mpr hr), one_mul]

theorem phi_le_left_mul (hb : 0 < b) (hx : x ∈ Icc 0 d) :
    phi b d x ≤ 2 / b * x := by
  refine (phi_le_left hb hx).trans ((chi_le_two_mul (div_nonneg hx.1 hb.le)).trans_eq ?_)
  ring

theorem phi_le_right_mul (hb : 0 < b) (hx : x ∈ Icc 0 d) :
    phi b d x ≤ 2 / b * (d - x) := by
  refine (phi_le_right hb hx).trans ((chi_le_two_mul
    (div_nonneg (sub_nonneg.mpr hx.2) hb.le)).trans_eq ?_)
  ring

theorem abs_phiD_le (hb : 0 < b) (hx : x ∈ Icc 0 d) : |phiD b d x| ≤ scale b := by
  have hl := div_nonneg hx.1 hb.le
  have hr := div_nonneg (sub_nonneg.mpr hx.2) hb.le
  rw [phiD, abs_div, abs_of_pos hb, scale]
  apply div_le_div_of_nonneg_right _ hb.le
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (chi_nonneg hl), abs_of_nonneg (chi_nonneg hr), two_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (chi_le_one _)).trans
    (abs_deriv_chi_le hl)) ((mul_le_of_le_one_left (abs_nonneg _) (chi_le_one _)).trans
    (abs_deriv_chi_le hr))

theorem abs_phiDD_le (hb : 0 < b) (hx : x ∈ Icc 0 d) : |phiDD b d x| ≤ scale b ^ 2 := by
  have hl := div_nonneg hx.1 hb.le
  have hr := div_nonneg (sub_nonneg.mpr hx.2) hb.le
  rw [phiDD, abs_div, abs_sq, scale, div_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (chi_nonneg hl),
    abs_of_nonneg (chi_nonneg hr), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h₁ := (mul_le_of_le_one_right (abs_nonneg _) (chi_le_one ((d - x) / b))).trans
    (abs_deriv2_chi_le hl)
  have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left (abs_deriv_chi_le hl) (by norm_num : (0 : ℝ) ≤ 2))
    (abs_deriv_chi_le hr) (abs_nonneg _) (by linarith [bound_pos])
  have h₃ := (mul_le_of_le_one_left (abs_nonneg _) (chi_le_one (x / b))).trans
    (abs_deriv2_chi_le hr)
  nlinarith [two_le_bound]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate
