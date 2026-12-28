module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Shell
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Cube

/-! Choose the dyadic shrinkage before the temperature. Sliding gives
a gain in density, and the inner record leaves at least half the mass
outside the small cube. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Patch

open Collision (State)
open Collision.Fusion Collision.Fusion.Estimate
open NonGaussian Threshold Filter
open Critical (slidingConstant slidingConstant_pos)

variable {ν : State} {C L : ℝ}

private theorem gain_from_ratios (ρ : Slope) (hν : Active ν)
    (hC : 1 ≤ C) (hL : 0 < L)
    {m n t : ℕ} (hm : 0 < m) (hn : 18 ≤ n) (ht : 0 < t)
    (hg : 54 * slidingConstant * L ≤ (m:ℝ))
    (hf : 36 * C * slidingConstant * (m:ℝ) ≤ (n:ℝ))
    (hr : Charge.Regular (boxSum ν) (3-ρ.val) C (m * (n*t)))
    {z : Site} (hz : z ∈ box (6*t)) : L * A ν (m * (n*t)) ≤ twoPoint ν z := by
  have hp : 0 < n := by omega
  have hs := slidingConstant_pos
  have hc := zero_lt_one.trans_le hC
  have hx := hν.boxSum_pos (n*t)
  have hl : 18*t ≤ n*t := Nat.mul_le_mul_right t hn
  have hu := hl.trans (Nat.le_mul_of_pos_left _ hm)
  have hscale := Ratio.Window.box_multiple hν (mul_pos hp ht) hm
  have hhalf : boxSum ν (18*t) ≤ boxSum ν (n*t) / 2 := by
    have hq : (↑(18*t:ℕ):ℝ) / (m * (n*t):ℕ) ≤ 1 :=
      (div_le_one (by positivity)).mpr (Nat.cast_le.mpr hu)
    refine (hr (18*t) (by omega) hu).trans ?_
    refine (mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.rpow_le_self_of_le_one (by positivity) hq
        (show (1:ℝ) ≤ 3-ρ.val by linarith only [ρ.property.2])) hc.le)
      hscale (hν.boxSum_pos _).le (by positivity)).trans ?_
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul m, Nat.cast_mul n]
    calc
      _ = (36 * C * slidingConstant * m / n) * (boxSum ν (n*t) / 2) := by field_simp; ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr hf)
  have haxis := Record.Axis.regular_shell hν.regular (mul_pos hp ht) hl hhalf
  calc
    _ ≤ L * (slidingConstant * m^2 * boxSum ν (n*t) / (↑(m*(n*t):ℕ):ℝ)^3) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hscale (by positivity)) hL.le
    _ = (slidingConstant * L / m) * (boxSum ν (n*t) / (↑(n*t:ℕ):ℝ)^3) := by
      rw [Nat.cast_mul m]
      field_simp
    _ ≤ (1/54) * (boxSum ν (n*t) / (↑(n*t:ℕ):ℝ)^3) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr (by linarith only [hg]))
        (by positivity)
    _ ≤ axial ν (18*t) := haxis
    _ ≤ twoPoint ν z :=
      hν.magnetic_order.axis_le ((Charge.Cube.l1_le hz).trans (by omega))

/-- Any prescribed gain is available at a fixed small fraction of
the inner radius, uniformly over its ordinary records. -/
theorem gain_at (ρ : Slope) (hC : 1 ≤ C) (hL : 0 < L) :
    ∃ d : ℕ, 4 ≤ d ∧ ∀ {ν : State}, Active ν → ∀ i, d ≤ i →
    Charge.Regular (boxSum ν) (3-ρ.val) C (2^i) →
      ∀ z ∈ box (6 * 2^(i-d)), L * A ν (2^i) ≤ twoPoint ν z := by
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  obtain ⟨b,hb⟩ := (hpow.eventually_ge_atTop (54 * slidingConstant * L)).exists
  obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop 5).and
    (hpow.eventually_ge_atTop (36 * C * slidingConstant * 2^b))).exists
  refine ⟨b+k, by omega, fun {ν} hν i hi hreg z hz => ?_⟩
  have he : 2^i = 2^b * (2^k * 2^(i-(b+k))) := by
    rw [← mul_assoc, ← pow_add, ← pow_add, Nat.add_sub_of_le hi]
  rw [he] at hreg ⊢
  exact gain_from_ratios ρ hν hC hL (by positivity)
    (le_trans (by decide : 18 ≤ 2^5) (Nat.pow_le_pow_right (by decide) hk)) (by positivity)
    (by simpa only [Nat.cast_pow,Nat.cast_two] using hb)
    (by simpa only [Nat.cast_pow,Nat.cast_two] using hk') hreg hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Patch
