module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Representative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Left endpoints of dyadic angular cells -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular

open StatisticalMechanics PhaseDiagram
open Equator.Plane (digit coordinate)
open Equator.Plane.Angle (bin bit turn unit coordinate_turn earlier recover)
open Filter Real Set
open scoped Topology

private def endpoint (n : ℕ) (x : Spin 2) : ℝ :=
  (bin n (coordinate x) : ℝ) / (2 : ℝ) ^ n

private theorem endpoint_le (n : ℕ) (x : Spin 2) : endpoint n x ≤ coordinate x := by
  apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ n)).mpr
  rw [mul_comm]
  exact Nat.floor_le (mul_nonneg (by positivity) (unit x).1)

private theorem endpoint_mem (n : ℕ) (x : Spin 2) : endpoint n x ∈ Ico (0 : ℝ) 1 :=
  ⟨div_nonneg (Nat.cast_nonneg _) (by positivity), (endpoint_le n x).trans_lt (unit x).2⟩

private theorem gap_lt (n : ℕ) (x : Spin 2) :
    coordinate x - endpoint n x < (2 : ℝ)⁻¹ ^ n := by
  have hp : 0 < (2 : ℝ) ^ n := by positivity
  rw [inv_pow, ← one_div, lt_div_iff₀ hp, sub_mul, endpoint,
    div_mul_cancel₀ _ hp.ne', mul_comm (coordinate x)]
  apply sub_lt_iff_lt_add.mpr
  rw [add_comm, bin]
  exact Nat.lt_floor_add_one ((2 : ℝ) ^ n * coordinate x)

/-- The unique spin at the left endpoint of the dyadic cell with record `u`. -/
def canonical (n : ℕ) (u : Bits n) : Spin 2 :=
  let x := spin n u
  turn ((bin n (coordinate x) : ℝ) / (2 : ℝ) ^ n - coordinate x) x

variable {n : ℕ}

/-- The normalized coordinate of the canonical spin is the left endpoint of its cell. -/
theorem coordinate_canonical (u : Bits n) :
    coordinate (canonical n u) =
      (bin n (coordinate (spin n u)) : ℝ) / (2 : ℝ) ^ n := by
  have h := endpoint_mem n (spin n u)
  have he : coordinate (spin n u) + (endpoint n (spin n u) - coordinate (spin n u)) =
      endpoint n (spin n u) := by ring
  change coordinate (turn (endpoint n (spin n u) - coordinate (spin n u)) (spin n u)) = _
  exact (coordinate_turn (he.symm ▸ h)).trans he

@[simp] theorem read_canonical (u : Bits n) : read n (canonical n u) = u := by
  have hbin : bin n (coordinate (canonical n u)) = bin n (coordinate (spin n u)) := by
    rw [coordinate_canonical, bin, mul_div_cancel₀ _ (by positivity), Nat.floor_natCast]
  trans read n (spin n u)
  swap
  · exact read_spin u
  funext i
  change bit i.val (coordinate (canonical n u)) = bit i.val (coordinate (spin n u))
  simp only [bit, earlier hbin i.isLt]

/-- The canonical spin has a terminating binary record. -/
theorem canonical_tail (u : Bits n) (k : ℕ) (hk : n ≤ k) :
    digit k (canonical n u) = false := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  change bit (n + j) (coordinate (canonical n u)) = false
  let b := bin n (coordinate (spin n u))
  have h : (2 : ℝ) ^ (n + j + 1) * ((b : ℝ) / (2 : ℝ) ^ n) = ((2 ^ j * b * 2 : ℕ) : ℝ) := by
    push_cast
    rw [pow_succ, pow_add]
    field_simp
  rw [bit, bin, coordinate_canonical]
  change decide (⌊(2 : ℝ) ^ (n + j + 1) * ((b : ℝ) / (2 : ℝ) ^ n)⌋₊ % 2 = 1) = false
  rw [h, Nat.floor_natCast, Nat.mul_mod_left]
  decide

/-- Refining the angular record makes its left endpoint converge to the original spin. -/
theorem canonical_tendsto (x : Spin 2) :
    Tendsto (fun n => canonical n (read n x)) atTop (𝓝 x) := by
  have ht : Tendsto (fun n => coordinate (canonical n (read n x))) atTop (𝓝 (coordinate x)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2 : ℝ)⁻¹)
      (by norm_num)
    filter_upwards [hpow.eventually (gt_mem_nhds hε)] with n hn
    have he : coordinate (canonical n (read n x)) = endpoint n x := by
      rw [coordinate_canonical, same_bin (read_spin (read n x))]
      rfl
    rw [Real.dist_eq, he, abs_of_nonpos (sub_nonpos.mpr (endpoint_le n x)), neg_sub]
    exact (gap_lt n x).trans hn
  let r (a : ℝ) := XY.point.symm (Circle.exp (π - 2 * π * a))
  have hc : Continuous r := XY.point.symm.continuous.comp (Circle.exp.continuous.comp
    (continuous_const.sub (continuous_const.mul continuous_id)))
  have he (y : Spin 2) : r (coordinate y) = y := by
    dsimp only [r]
    rw [recover, XY.point.symm_apply_apply]
  simpa only [Function.comp_def, he] using (hc.tendsto (coordinate x)).comp ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular
end
