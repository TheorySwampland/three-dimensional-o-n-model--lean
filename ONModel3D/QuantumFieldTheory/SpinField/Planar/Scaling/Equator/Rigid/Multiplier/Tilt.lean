module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Multiplier.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Multiplier.Coordinate
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Ring

/-! Analytic realization of the upper-edge tests. The rational
coordinate only needs to be holomorphic near the closed double strip.
Its two ends stay in the compact disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip

open MeasureTheory Set Complex Polynomial
open scoped Real

def tilt (p : ℝ[X]) (z : ℂ) := I * aeval (disk z) p

theorem tilt_diff (p : ℝ[X]) {z : ℂ} (hz : |z.im| ≤ π) :
    DifferentiableAt ℂ (tilt p) z := by
  have hd := (p.hasDerivAt_aeval (disk z)).differentiableAt.comp z (disk_diff hz)
  exact (differentiableAt_const I).mul hd

theorem tilt_bound (p : ℝ[X]) : ∃ B, ∀ z : ℂ, |z.im| ≤ π → ‖tilt p z‖ ≤ B := by
  have hc : Continuous (fun z : ℂ => I * aeval z p) := continuous_const.mul p.continuous_aeval
  obtain ⟨B, _, hB⟩ := ((isCompact_closedBall (0 : ℂ) 1).image hc).isBounded.exists_pos_norm_lt
  exact ⟨B, fun z hz => (hB _ (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr (disk_norm hz)))).le⟩

theorem tilt_zero {p : ℝ[X]} (hp : p.coeff 0 = 0) : tilt p 0 = 0 := by
  rw [tilt, disk_zero, ← coeff_zero_eq_aeval_zero', hp, map_zero, mul_zero]

theorem tilt_deriv (p : ℝ[X]) : HasDerivAt (tilt p) (I * (p.coeff 1 / 4)) 0 := by
  have hd := ((p.hasDerivAt_aeval (disk 0)).comp 0 disk_deriv).const_mul I
  rw [disk_zero, ← coeff_zero_eq_aeval_zero', coeff_derivative, zero_add, Nat.cast_zero, zero_add,
    mul_one, Complex.coe_algebraMap] at hd
  simpa only [tilt, Function.comp_def, div_eq_mul_inv, one_mul] using! hd

theorem tilt_base (p : ℝ[X]) (t : ℝ) : (tilt p t).re = 0 := by
  rw [tilt, disk_base, show aeval (base t : ℂ) p = ((p.eval (base t) : ℝ) : ℂ) from
    aeval_algebraMap_apply_eq_algebraMap_eval _ _, mul_re, I_re, I_im, ofReal_im]
  ring

theorem tilt_rim {p q : ℝ[X]} (h : Represents q p) (t : ℝ) :
    (tilt p ((t : ℂ) - π * I)).re = height (ratio t) * q.eval (ratio t) := by
  rw [tilt, disk_rim, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub]
  exact h.2 _ (Ioo_subset_Icc_self (ratio_mem _))

theorem tilt_price {p q : ℝ[X]} (h : Represents q p) :
    π * (deriv (tilt p) 0).im = ∫ r in Ioo (0 : ℝ) 1, height r * q.eval r := by
  rw [(tilt_deriv p).deriv, h.integral]
  simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip
end
