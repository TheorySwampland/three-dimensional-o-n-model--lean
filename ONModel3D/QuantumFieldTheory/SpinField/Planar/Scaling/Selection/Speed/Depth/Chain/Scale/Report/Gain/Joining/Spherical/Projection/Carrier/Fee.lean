module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Support.Fee
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Support prices are stored in the coordinates of the pressure
space. Extracting a support pays both scalar and activity fees,
independently of the number of sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Carrier

variable {E G U V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {C : ℝ}

variable {b p k a D R : ℝ} {n : ℕ}

theorem positive (hb : 1 ≤ b) (p k : ℝ) (n : ℕ) :
    0 < Price.weight b p (4*k) n := by
  have hh : 0 < b := zero_lt_one.trans_le hb
  unfold Price.weight Price.extra
  split <;> positivity

theorem reserve (hb : 1 ≤ b) (hp : 0 ≤ p) (hk : 0 ≤ k) (ha : a ≤ 4) (n : ℕ) :
    exp (a*(k*n)) ≤ Price.weight b p (4*k) n := by
  unfold Price.weight
  have he : 1 ≤ Price.extra b p n := by
    unfold Price.extra
    split
    · exact one_le_rpow hb hp
    exact le_rfl
  refine le_trans (b := exp (4*k*n)) ?_ (le_mul_of_one_le_right (exp_pos _).le he)
  rw [exp_le_exp,mul_assoc]
  exact mul_le_mul_of_nonneg_right ha (by positivity)

def scale (b p k : ℝ) (n : ℕ) (T : G →L[ℝ] E) :=
  (Price.weight b p (4*k) n)⁻¹ • T

theorem scale_bound (hb : 1 ≤ b) (hp : 0 ≤ p) (hk : 0 ≤ k) (ha : a ≤ 4)
    (n : ℕ) {T : G →L[ℝ] E} (ht : ‖T‖ ≤ D) :
    ‖scale b p k n T‖ * exp (a*(k*n)) ≤ D := by
  have hh := positive hb p k n
  unfold scale
  refine (mul_le_mul_of_nonneg_right (norm_smul_le ((Price.weight b p (4*k) n)⁻¹) T) (exp_pos _).le).trans ?_
  rw [Real.norm_of_nonneg (inv_pos.mpr hh).le,mul_right_comm]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ht
  exact (inv_mul_le_iff₀ hh).mpr (by rw [mul_one]; exact reserve hb hp hk ha n)

theorem transport (hb : 1 ≤ b) (m : ℕ) (T : G →L[ℝ] E) (x : G)
    (hp : Price.weight b p (4*k) m * ‖T‖ ≤ R * Price.weight b p (4*k) n) :
    ‖Price.weight b p (4*k) m • scale b p k n T x‖ ≤ R * ‖x‖ := by
  have hn := positive hb p k n
  have hm := positive hb p k m
  rw [norm_smul_of_nonneg hm.le,scale,_root_.smul_apply,norm_smul_of_nonneg (inv_pos.mpr hn).le]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (T.le_opNorm x)
    (inv_pos.mpr hn).le) hm.le).trans ?_
  rw [← mul_assoc,← mul_assoc,mul_right_comm _ _ ‖T‖,← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hn).mpr hp) (norm_nonneg _)

end Carrier


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
