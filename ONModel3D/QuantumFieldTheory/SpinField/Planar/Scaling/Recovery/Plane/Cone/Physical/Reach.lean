module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Ray.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Physical.Difference
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Physical

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Light.Plane (Hilbert nested_le time)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "H" => Hilbert hν (nested_le U hW) ht
local notation "τ" => time hν (nested_le U hW) ht
local notation "L" => shift hν hW ht

set_option maxHeartbeats 900000 in
/-- Vanishing on a sufficiently close translated interval determines
the reading at its base point after positive heat. -/
theorem read_step {s : ℝ} (hs : 0 < s) (x : H) (f : H →L[ℂ] ℂ)
    (y d : ℂ) (hd : 8388608 * ‖d‖ ≤ s)
    (h : ∀ u : ℝ, 1 ≤ u → u ≤ 2 → f (L (y + u • d) (τ ((s : ℂ)*Complex.I) x)) = 0) :
    f (L y (τ ((s : ℂ)*Complex.I) x)) = 0 := by
  let S := τ ((s : ℂ)*Complex.I)
  let F := f.comp (L y)
  change F (S x) = 0
  have hlim : Tendsto (fun m : ℕ => (1/2 : ℝ)^m * (‖F‖ * ‖x‖)) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).mul_const (‖F‖ * ‖x‖)
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto hlim
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let e : ℂ := (m : ℝ)⁻¹ • d
  let V := L e
  have hv : ‖V‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      simpa only [one_mul] using shift_contract hν hW ht e v
  have hzero (a : ℕ) (ha : m ≤ a) (hb : a ≤ 2*m) : F ((V^a) (S x)) = 0 := by
    let u : ℝ := (a : ℝ)/(m : ℝ)
    have ha' : (m : ℝ) ≤ a := by exact_mod_cast ha
    have hb' : (a : ℝ) ≤ 2*(m : ℝ) := by exact_mod_cast hb
    have hu : 1 ≤ u := (le_div_iff₀ hm').mpr (by simpa only [one_mul] using ha')
    have hu' : u ≤ 2 := (div_le_iff₀ hm').mpr hb'
    have hs' : a • e = u • d := by
      dsimp only [e,u]
      rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,div_eq_mul_inv]
    have he : V^a = L (a • e) := power_shift hν hW ht e a
    change f (L y ((V^a) (S x))) = 0
    rw [he,hs',← mul_apply_eq_comp,← shift_add]
    exact h u hu hu'
  have hscale : (m : ℝ) * ‖e‖ = ‖d‖ := by
    dsimp only [e]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hm'),← mul_assoc,
      mul_inv_cancel₀ hm'.ne',one_mul]
  have hsize : 8388608 * (m : ℝ) * ‖e‖ ≤ s := by
    rwa [mul_assoc,hscale]
  have hnorm : ‖(1-V)^m * S‖ ≤ (1/8 : ℝ)^m :=
    heat_difference hν hW ht e hs hm hsize
  have hvx : ‖((1-V)^m) (S x)‖ ≤ (1/8 : ℝ)^m * ‖x‖ :=
    (((1-V)^m * S).le_opNorm x).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
  refine (Ray.interval hv (norm_nonneg F) (map_add F) (F.le_opNorm) hzero).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hvx (norm_nonneg F)) (by positivity : 0 ≤ (4 : ℝ)^m)).trans_eq ?_
  rw [show (1/2 : ℝ) = 4*(1/8) by norm_num,mul_pow]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Physical
end
