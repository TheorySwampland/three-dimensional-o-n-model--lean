module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Gate.Normalization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Clipping the numerator does not cost a reciprocal cutoff
scale. Use relative changes in the denominator instead. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Gate

open Filter Set Real
open QFTInfra.Foundation (Point)

theorem clip {a b s K : ℝ} (ha : 0 < a) (hK : 0 ≤ K)
    (hs : 0 ≤ s) (ht : s ≤ 1) (he : a ≤ (1+s)*b) :
    min 4 (K*a^2) ≤ min 4 (K*b^2) + 12*s := by
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le he 2) hK
  rw [mul_pow, mul_left_comm K] at hh
  rcases le_total 4 (K*b^2) with h|h
  · rw [min_eq_left h]
    exact (min_le_left ..).trans (le_add_of_nonneg_right (by positivity))
  rw [min_eq_right h]
  refine (min_le_right ..).trans (hh.trans ?_)
  have hv : (1+s)^2 ≤ 1+3*s := by linarith only [mul_le_of_le_one_left hs ht]
  linarith only [mul_le_mul_of_nonneg_right hv (mul_nonneg hK (sq_nonneg b)),
    mul_le_mul_of_nonneg_right h hs]

theorem clip_dist (x z : Point 2) {K : ℝ} (hK : 0 ≤ K) :
    dist (min 4 (K*((depth (x+z))⁻¹)^2)) (min 4 (K*((depth x)⁻¹)^2)) ≤
      24 * (‖z‖ / depth x) := by
  let r := ‖z‖ / depth x
  have ha := inv_pos.mpr (depth_pos (x+z))
  have hb := inv_pos.mpr (depth_pos x)
  have hh : 0 ≤ r := div_nonneg (norm_nonneg _) (depth_pos _).le
  have he := abs_le.mp (move x z)
  rw [Real.dist_eq,abs_le]
  by_cases hr : r ≤ 1/2
  · have h₁ : (depth x)⁻¹ ≤ (1+2*r)*(depth (x+z))⁻¹ := by
      linarith only [he.1,mul_nonneg hh ha.le]
    have h₂ : (depth (x+z))⁻¹ ≤ (1+2*r)*(depth x)⁻¹ := by
      have hu : 0 ≤ r*(1-2*r) := mul_nonneg hh (by linarith only [hr])
      linarith only [mul_le_mul_of_nonneg_left he.2 (show 0 ≤ 1+2*r by positivity),
        mul_nonneg hu ha.le]
    have h₃ : 2*r ≤ 1 := by linarith only [hr]
    constructor
    · linarith only [clip hb hK (by positivity) h₃ h₁]
    linarith only [clip ha hK (by positivity) h₃ h₂]
  have hu (v : ℝ) : 0 ≤ min 4 (K*v^2) := by positivity
  have hv (v : ℝ) : min 4 (K*v^2) ≤ 4 := min_le_left ..
  constructor
  · linarith only [hr,hu ((depth (x+z))⁻¹),hv ((depth x)⁻¹)]
  linarith only [hr,hv ((depth (x+z))⁻¹),hu ((depth x)⁻¹)]

theorem parameters_dist (x z : Point 2) {K : ℝ} (hK : 0 ≤ K) :
    dist (parameters x z K) (parameters x 0 K) ≤ 24 * (‖z‖ / depth x) := by
  have ha := depth_pos (x+z)
  have hb := depth_pos x
  have hh : 0 ≤ ‖z‖ / depth x := by positivity
  simp only [parameters,Prod.dist_eq,max_le_iff,add_zero,smul_zero,dist_zero_right]
  refine ⟨(direction_dist x z).trans (by linarith only [hh]),?_,?_,clip_dist x z hK⟩
  · rw [norm_smul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hb).le,
      Real.norm_of_nonneg (inv_pos.mpr ha).le]
    have he := mul_le_of_le_one_left (norm_nonneg z) (unit (x+z))
    refine (mul_le_mul_of_nonneg_left he (inv_pos.mpr hb).le).trans ?_
    rw [inv_mul_eq_div]
    linarith only [hh]
  rw [Real.dist_eq]
  exact (move x z).trans ((mul_le_of_le_one_right hh (unit _)).trans (by linarith only [hh]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Gate
end
