module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Return.Pair
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth
import Mathlib.Tactic.FieldSimp

/-! At a fixed radius the calibrated volume is bounded on every mesh.
Near zero the record inequality on the selected indices improves
this to a linear bound in the physical radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price

open Filter Critical NonGaussian NonGaussian.Threshold
open Harmonic.Spatial (unit unit_pos unit_zero)
open Harmonic.Magnetic (mesh)
open Scaling.Collision.Ring (reach spinUnit)
open Scaling.FirstZero.Return (Tail)
open scoped Topology

variable {ν : History.State} {r : ℝ}

private theorem reach_le (hr : 0 < r) (n : ℕ) :
    (reach n r : ℝ) ≤ r * ↑(2^n : ℕ) := by
  rw [Nat.cast_pow,Nat.cast_two]
  exact (Nat.floor_le (div_nonneg hr.le (unit_pos n).le)).trans_eq
    (by rw [unit,div_inv_eq_mul])

theorem volume_nonneg (A : Sample.Family ν) (r : ℝ) (n : ℕ) : 0 ≤ volume A r n :=
  mul_nonneg (mul_nonneg (pow_nonneg (unit_pos n).le _) (sq_nonneg _))
    (boxSum_pos A.calibrate.free _).le

private theorem volume_le (A : Sample.Family ν) {n : ℕ} {C D : ℝ} (hd : 0 ≤ D)
    (hc : (A.z (mesh n)).val ^ 2 * boxDensity ν (meshRadius (mesh n)) ≤ C)
    (h : boxSum ν (reach n r) ≤ D * boxSum ν (2^n)) :
    volume A r n ≤ D * C := by
  rw [Harmonic.Magnetic.radius,boxDensity,Nat.cast_pow,Nat.cast_two] at hc
  refine (mul_le_mul_of_nonneg_left h
    (mul_nonneg (pow_nonneg (unit_pos n).le _) (sq_nonneg (spinUnit A.z n)))).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hc hd)
  rw [unit,spinUnit,inv_pow,div_eq_mul_inv]
  ring

private theorem fixed_box (A : Sample.Family ν) (hr : 0 < r) (n : ℕ) :
    boxSum ν (reach n r) ≤ max 1 (slidingConstant * r^2) * boxSum ν (2^n) := by
  have hν := A.calibrate.free
  have hn : 0 < (2:ℕ)^n := by positivity
  have hX := boxSum_pos hν (2^n)
  rcases le_total (reach n r) (2^n) with hm | hm
  · exact (boxSum_mono hν hm).trans (le_mul_of_one_le_left hX.le (le_max_left ..))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) hX.le)
  have hp : 0 < (reach n r : ℝ) := Nat.cast_pos.mpr (hn.trans_le hm)
  have hk := slidingConstant_pos
  calc
    _ ≤ slidingConstant * (boxSum ν (2^n) / (↑(2^n : ℕ) : ℝ)^2) * (reach n r : ℝ)^2 :=
      (div_le_iff₀ (sq_pos_of_pos hp)).mp (boxSum_scale hν hn hm)
    _ ≤ slidingConstant * (boxSum ν (2^n) / (↑(2^n : ℕ) : ℝ)^2) * (r * ↑(2^n : ℕ))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le (reach_le hr n) _) (by positivity)
    _ = _ := by field_simp

theorem volume_limit (A : Sample.Family ν) (U : Tail) (hr : 0 < r) :
    Tendsto (volume A r) (U.val : Filter ℕ) (𝓝 (mass A U r)) := by
  obtain ⟨C,_,hc⟩ := A.calibrate.bound
  have hm : Set.Icc 0 (max 1 (slidingConstant * r^2) * C) ∈ U.val.map (volume A r) := by
    refine Ultrafilter.mem_map.mpr (Eventually.of_forall fun n => ?_)
    exact ⟨volume_nonneg A r n, volume_le A (zero_le_one.trans (le_max_left ..))
      (hc (mesh n)).2 (fixed_box A hr n)⟩
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  rw [Ultrafilter.coe_map] at hx
  exact tendsto_nhds_limUnder ⟨x,hx⟩

theorem mass_nonneg (A : Sample.Family ν) (U : Tail) (hr : 0 < r) : 0 ≤ mass A U r :=
  ge_of_tendsto' (volume_limit A U hr) (volume_nonneg A r)

theorem mass_small (A : Sample.Family ν) {U : Tail} (he : A.E ∈ U.val) :
    Tendsto (mass A U) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := A.calibrate.bound
  have hl : Tendsto (fun r : ℝ => 2*r*C) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul 2).mul_const C).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  refine squeeze_zero' (hp.mono fun _ hr => mass_nonneg A U hr) ?_ hl
  filter_upwards [hp,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with r hr hr'
  change r < 1 at hr'
  refine le_of_tendsto (volume_limit A U hr) ?_
  have hs : ∀ᶠ n in (U.val : Filter ℕ), n ∈ A.E := he
  filter_upwards [hs,((unit_zero tendsto_id).eventually_le_const hr).filter_mono U.property]
    with n hn hu
  have hi : 1 ≤ reach n r := Nat.le_floor (by
    rw [Nat.cast_one]
    exact (one_le_div (unit_pos n)).mpr hu)
  have hj : reach n r ≤ 2^n := Nat.cast_le.mp
    ((reach_le hr n).trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hr'.le))
  have hreg := Return.mass_bound A.calibrate.free zero_le_one
    (le_add_of_nonneg_right A.records.positive.le) (A.records.selected n hn)
  have hb := hreg _ hi hj
  rw [zero_add,Real.rpow_one,Real.rpow_one] at hb
  refine volume_le A (by positivity) (hc (mesh n)).2 (hb.trans ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((div_le_iff₀ (by positivity : (0:ℝ) < (↑(2^n : ℕ) : ℝ))).mpr (reach_le hr n)) zero_le_two)
    (boxSum_pos A.calibrate.free _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price
