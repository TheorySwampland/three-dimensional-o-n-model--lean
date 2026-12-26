module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple.Definition
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Window.Control
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Position
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Cube
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower.Kernel

/-! In the background for the reverse exchange, the short ordinary
pair must absorb a fixed number of other pairings. Choose two dyadic
ratios in that order, first for the gain in the magnetic density,
then for the fraction of mass removed from the inner box. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Patch

open NonGaussian Threshold Filter
open Critical (slidingConstant slidingConstant_pos)

variable {ν : State} {C L : ℝ}

private theorem gain_from_ratios (ρ : Slope) (hν : IsFreeBoundaryState betaChi ν)
    (hC : 1 ≤ C) (hL : 0 < L)
    {m n t : ℕ} (hm : 0 < m) (hn : 18 ≤ n) (ht : 0 < t)
    (hg : 54 * slidingConstant * L ≤ (m:ℝ))
    (hf : 36 * C * slidingConstant * (m:ℝ) ≤ (n:ℝ))
    (hr : Charge.Regular (boxSum ν) (3-ρ.val) C (m * (n*t)))
    {z : Site} (hz : z ∈ box (6*t)) : L * A ν (m * (n*t)) ≤ twoPoint ν z := by
  have hp : 0 < n := by omega
  have hs := slidingConstant_pos
  have hc := zero_lt_one.trans_le hC
  have hx := boxSum_pos hν (n*t)
  have hl : 18*t ≤ n*t := Nat.mul_le_mul_right t hn
  have hu := hl.trans (Nat.le_mul_of_pos_left _ hm)
  have hscale := NearLeg.box_multiple hν (mul_pos hp ht) hm
  have hhalf : boxSum ν (18*t) ≤ boxSum ν (n*t) / 2 := by
    have hq : (↑(18*t:ℕ):ℝ) / (m * (n*t):ℕ) ≤ 1 :=
      (div_le_one (by positivity)).mpr (Nat.cast_le.mpr hu)
    refine (hr (18*t) (by omega) hu).trans ?_
    refine (mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.rpow_le_self_of_le_one (by positivity) hq
        (show (1:ℝ) ≤ 3-ρ.val by linarith only [ρ.property.2])) hc.le)
      hscale (boxSum_pos hν _).le (by positivity)).trans ?_
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul m, Nat.cast_mul n]
    calc
      _ = (36 * C * slidingConstant * m / n) * (boxSum ν (n*t) / 2) := by field_simp; ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr hf)
  have haxis := axial_lower_of_half hν (mul_pos hp ht) hl hhalf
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
      Charge.twoPoint_axis_le hν ((Charge.Cube.l1_le hz).trans (by omega))

/-- Any prescribed gain is available at a fixed small fraction of
the inner radius, uniformly over its ordinary records. -/
theorem gain_at (ρ : Slope) (hν : IsFreeBoundaryState betaChi ν) (hC : 1 ≤ C) (hL : 0 < L) :
    ∃ d : ℕ, 4 ≤ d ∧ ∀ i, d ≤ i → Charge.Regular (boxSum ν) (3-ρ.val) C (2^i) →
      ∀ z ∈ box (6 * 2^(i-d)), L * A ν (2^i) ≤ twoPoint ν z := by
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  obtain ⟨b,hb⟩ := (hpow.eventually_ge_atTop (54 * slidingConstant * L)).exists
  obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop 5).and
    (hpow.eventually_ge_atTop (36 * C * slidingConstant * 2^b))).exists
  refine ⟨b+k, by omega, fun i hi hreg z hz => ?_⟩
  have he : 2^i = 2^b * (2^k * 2^(i-(b+k))) := by
    rw [← mul_assoc, ← pow_add, ← pow_add, Nat.add_sub_of_le hi]
  rw [he] at hreg ⊢
  exact gain_from_ratios ρ hν hC hL (by positivity)
    (le_trans (by decide : 18 ≤ 2^5) (Nat.pow_le_pow_right (by decide) hk)) (by positivity)
    (by simpa only [Nat.cast_pow,Nat.cast_two] using hb)
    (by simpa only [Nat.cast_pow,Nat.cast_two] using hk') hreg hz

/-- Log-convexity of the second harmonic propagates the outer record
to every displacement between the two groups of sites. -/
theorem charge_lower_at (ρ : Slope) (hν : IsFreeBoundaryState betaChi ν) (hC : 1 ≤ C) :
    ∃ b : ℝ, 0 < b ∧ ∀ j : ℕ, 1 ≤ j → Charge.Regular (B ν) (-ρ.val) C (2^j) →
      ∀ y, Triple.Remote j y → b * B ν (2^j)^2 ≤ Charge.kernel ν (far (2^j)-y) := by
  obtain ⟨b,hb,h⟩ := ResidencePower.amplitude_multiple hν ρ.val hC 24
  refine ⟨b^2, by positivity, fun j hj hr y hy => ?_⟩
  have hy' : far (2^j) - y ∈ box (8 * 2^j) := by
    rw [Critical.mem_box_norm, ← dist_eq_norm, Nat.cast_mul, Nat.cast_pow, Nat.cast_two,
      Nat.cast_ofNat]
    exact hy.2
  rw [← mul_pow]
  refine (pow_le_pow_left₀ (mul_pos hb (Qualification.amplitude_pos hν _)).le (h j hj hr) 2).trans ?_
  rw [Qualification.amplitude, Real.sq_sqrt (Charge.axial_nonneg hν _)]
  exact Charge.kernel_axis_le hν ((Charge.Cube.l1_le hy').trans (by omega))

theorem gain (hν : IsFreeBoundaryState betaChi ν) (hC : 1 ≤ C) (hL : 0 < L) :
    ∃ d : ℕ, 4 ≤ d ∧ ∀ i, d ≤ i → Charge.Regular (boxSum ν) (5/4) C (2^i) →
      ∀ z ∈ box (6 * 2^(i-d)), L * A ν (2^i) ≤ twoPoint ν z := by
  have he : 3 - Slope.base.val = 5/4 := by norm_num [Slope.base]
  simpa only [he] using gain_at Slope.base hν hC hL

theorem charge_lower (hν : IsFreeBoundaryState betaChi ν) (hC : 1 ≤ C) :
    ∃ b : ℝ, 0 < b ∧ ∀ j : ℕ, 1 ≤ j → Charge.Regular (B ν) (-(7/4)) C (2^j) →
      ∀ y, Triple.Remote j y → b * B ν (2^j)^2 ≤ Charge.kernel ν (far (2^j)-y) :=
  charge_lower_at Slope.base hν hC

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Patch
