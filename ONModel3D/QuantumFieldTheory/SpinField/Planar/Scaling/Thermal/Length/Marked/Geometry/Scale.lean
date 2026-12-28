module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Interior
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Mark.Background
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Shell
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Cube

/-! The magnetic record has an exponent independent of the charge
record. Only the lower bound one on the former exponent enters the
gain on a smaller cube. In particular this includes the linear case. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Geometry

open Collision (State)
open Collision.Fusion (A)
open Return (Active)
open NonGaussian Threshold Filter
open Critical (slidingConstant slidingConstant_pos)

variable {ν : State} {p C L : ℝ}

theorem lower (hp : 1 ≤ p) (hC : 1 ≤ C) (m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j : ℕ in atTop, ∀ {ν : State}, Active ν →
      Charge.Regular (boxSum ν) p C (2^j) →
      ∀ z ∈ box (m * 2^j), A ν (2^j) ≤ K * twoPoint ν z := by
  obtain ⟨N,c,_,hc,h⟩ := Record.Axis.restricted_multiple (3*m) hp (zero_lt_one.trans_le hC)
  refine ⟨c⁻¹,inv_pos.mpr hc,?_⟩
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).eventually_ge_atTop N]
    with j hj ν hν hr z hz
  rw [← inv_mul_le_iff₀ (inv_pos.mpr hc),inv_inv]
  refine (h hν.regular hj hr).trans (hν.magnetic_order.axis_le ?_)
  rw [Nat.mul_assoc]
  exact Charge.Cube.l1_le hz

private theorem shell (he : 1 ≤ p) (hν : Active ν)
    (hC : 1 ≤ C) (hL : 0 < L)
    {m n t : ℕ} (hm : 0 < m) (hn : 18 ≤ n) (ht : 0 < t)
    (hg : 54 * slidingConstant * L ≤ (m:ℝ))
    (hf : 36 * C * slidingConstant * (m:ℝ) ≤ (n:ℝ))
    (hr : Charge.Regular (boxSum ν) p C (m * (n*t)))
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
        he) hc.le)
      hscale (hν.boxSum_pos _).le (by positivity)).trans ?_
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul m, Nat.cast_mul n]
    calc
      _ = (36 * C * slidingConstant * m / n) * (boxSum ν (n*t) / 2) := by field_simp; ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr hf)
  have haxis := Record.Axis.regular_shell hν.regular (mul_pos hp ht) hl hhalf
  have hs' := Ratio.Mark.density_slide hν (mul_pos hp ht) hm
  refine le_trans ?_ (haxis.trans (hν.magnetic_order.axis_le
    ((Charge.Cube.l1_le hz).trans (by omega))))
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hm : 0 < (m:ℝ))
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hs' hL.le).trans ?_
  change L * (slidingConstant * A ν (n*t)) ≤ m * (1/54 * A ν (n*t))
  linarith only [mul_le_mul_of_nonneg_right hg (hν.A_pos (mul_pos hp ht)).le]

/-- Any prescribed gain is available at a fixed small fraction of
the inner radius, uniformly over its ordinary records. -/
theorem gain (hp : 1 ≤ p) (hC : 1 ≤ C) (hL : 0 < L) :
    ∃ d : ℕ, 5 ≤ d ∧ ∀ {ν : State}, Active ν → ∀ i, d ≤ i →
    Charge.Regular (boxSum ν) p C (2^i) →
      ∀ z ∈ box (6 * 2^(i-d)), L * A ν (2^i) ≤ twoPoint ν z := by
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  obtain ⟨b,hb⟩ := (hpow.eventually_ge_atTop (54 * slidingConstant * L)).exists
  obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop 5).and
    (hpow.eventually_ge_atTop (36 * C * slidingConstant * 2^b))).exists
  refine ⟨b+k, by omega, fun {ν} hν i hi hreg z hz => ?_⟩
  have he : 2^i = 2^b * (2^k * 2^(i-(b+k))) := by
    rw [← mul_assoc, ← pow_add, ← pow_add, Nat.add_sub_of_le hi]
  rw [he] at hreg ⊢
  exact shell hp hν hC hL (by positivity)
    (le_trans (by decide : 18 ≤ 2^5) (Nat.pow_le_pow_right (by decide) hk)) (by positivity)
    (by simpa only [Nat.cast_pow,Nat.cast_two] using hb)
    (by simpa only [Nat.cast_pow,Nat.cast_two] using hk') hreg hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Geometry
