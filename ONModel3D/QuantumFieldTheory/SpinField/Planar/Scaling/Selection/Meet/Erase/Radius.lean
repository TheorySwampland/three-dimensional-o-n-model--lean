module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose an integer protection radius simultaneously for spatial
decorrelation and erasure. The exponential likelihood estimate is
used at all depths, including the first few steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Erase

open Finset

variable {κ r : ℝ}

def radius (r : ℝ) (n : ℕ) := ⌈(r^n)⁻¹⌉₊

def price (κ : ℝ) (d : ℕ) := 27 * 2^(d*3) * κ⁻¹

theorem price_pos (hκ : 0 < κ) (d : ℕ) : 0 < price κ d := by unfold price; positivity

theorem radius_pos (hr : 0 < r) (n : ℕ) : 0 < radius r n :=
  Nat.ceil_pos.mpr (inv_pos.mpr (pow_pos hr _))

theorem radius_lower (hr : 0 < r) (n : ℕ) : (radius r n : ℝ)⁻¹ ≤ r^n := by
  apply (inv_le_comm₀ (by exact_mod_cast radius_pos hr n : (0:ℝ) < radius r n) (pow_pos hr n)).mpr
  exact Nat.le_ceil _

theorem radius_upper (hr : 0 < r) (hu : r < 1) (n : ℕ) :
    (radius r n : ℝ) * r^n ≤ 2 := by
  have hp := pow_pos hr n
  have hb := Nat.ceil_lt_add_one (inv_nonneg.mpr hp.le)
  refine (mul_le_mul_of_nonneg_right hb.le hp.le).trans ?_
  rw [add_mul,inv_mul_cancel₀ hp.ne',one_mul]
  linarith only [pow_le_one₀ hr.le hu.le (n := n)]

theorem choose (hκ : 0 < κ) (hu : κ < 1) (d : ℕ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ 1-κ = r^(d*3+1) := by
  have hx := sub_pos.mpr hu
  refine ⟨(1-κ)^(((d*3+1:ℕ):ℝ)⁻¹),Real.rpow_pos_of_pos hx _,?_,?_⟩
  · exact Real.rpow_lt_one hx.le (by linarith) (by positivity)
  exact (Real.rpow_inv_natCast_pow hx.le (Nat.succ_ne_zero (d*3))).symm

theorem cube (R : ℕ) (hR : 0 < R) (d : ℕ) :
    ((box (R^d)).card:ℝ) ≤ 27 * (R:ℝ)^(d*3) := by
  rw [StatisticalMechanics.PhaseDiagram.Pressure.box_card]
  push_cast
  rw [pow_mul,show (27:ℝ) = 3^3 by norm_num,← mul_pow]
  gcongr
  linarith only [one_le_pow₀ (by exact_mod_cast hR : (1:ℝ) ≤ R) (n := d)]

theorem volume (hκ : 0 < κ) (hr : 0 < r) (hu : r < 1) {d : ℕ}
    (he : 1-κ = r^(d*3+1)) (n : ℕ) :
    (box (radius r n ^ d)).card * ((1-κ)^n * κ⁻¹) ≤ price κ d * r^n := by
  rw [he,pow_right_comm r (d*3+1) n,pow_succ]
  refine (mul_le_mul_of_nonneg_right (cube _ (radius_pos hr n) d) (by positivity)).trans ?_
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ (radius r n:ℝ)*r^n)
    (radius_upper hr hu n) (d*3)
  rw [mul_pow] at hh
  calc
    _ = 27 * ((radius r n:ℝ)^(d*3) * (r^n)^(d*3)) * κ⁻¹ * r^n := by ring
    _ ≤ _ := by unfold price; gcongr

theorem expense {x P : ℝ} (hx : 0 ≤ x) (hr : 0 < r) (hu : r < 1)
    (hp : 0 ≤ P) {n : ℕ} (h : x ≤ P*r^n) : Real.exp x - 1 ≤ Real.exp P * P * r^n := by
  have he := Real.add_one_le_exp (-x)
  rw [Real.exp_neg] at he
  have hh := mul_le_mul_of_nonneg_left he (Real.exp_pos x).le
  rw [mul_inv_cancel₀ (Real.exp_pos x).ne'] at hh
  have hm := h.trans (mul_le_of_le_one_right hp (pow_le_one₀ hr.le hu.le))
  rw [mul_assoc]
  exact (show Real.exp x - 1 ≤ Real.exp x * x from by linarith only [hh]).trans
    (mul_le_mul (Real.exp_le_exp.mpr hm) h hx (Real.exp_pos _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Erase
