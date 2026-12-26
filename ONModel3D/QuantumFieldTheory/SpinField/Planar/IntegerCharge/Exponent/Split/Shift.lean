module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split.Setup
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward.Deficit
import Mathlib.Tactic.FieldSimp

/-! A fixed dyadic shift costs a uniform factor. The charge record
controls the amplitude loss, while box inclusion and the sliding bound
control the density in the two directions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split

open NonGaussian Scaling Scaling.Collision
open Critical (slidingConstant)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}

private theorem shift_rate (hν : IsFreeBoundaryState betaChi ν) {i j : ℕ} {K : ℝ}
    (ha : amp ν i ≤ K * amp ν j) (hm : mass ν j ≤ K * mass ν i) :
    rate ν i ≤ K^2 * rate ν j := by
  rw [rate, rate, ← mul_div_assoc, div_le_div_iff₀ (mass_pos hν i) (mass_pos hν j)]
  exact (mul_le_mul ha hm (mass_pos hν j).le ((amp_pos hν i).le.trans ha)).trans_eq (by ring)

theorem shift (h : Magnetic ν S z μ Δ) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i : ℕ,
      amp ν i ≤ C * amp ν (i+n) ∧
      mass ν (i+n) ≤ C * mass ν i ∧ mass ν i ≤ C * mass ν (i+n) ∧
      rate ν i ≤ C * rate ν (i+n) ∧ rate ν (i+n) ≤ C * rate ν i := by
  obtain ⟨A,_,hA⟩ := h.wide
  let D := A * ((2 : ℝ)^n)⁻¹ ^ (-(11 / 4) : ℝ)
  let K := max 1 (max D (max slidingConstant (((2 : ℝ)^n)^3)))
  have hK : 1 ≤ K := le_max_left ..
  have hD : D ≤ K := (le_max_left ..).trans (le_max_right ..)
  have hM : max slidingConstant (((2 : ℝ)^n)^3) ≤ K :=
    (le_max_right ..).trans (le_max_right ..)
  have hK' : K ≤ K^2 := le_self_pow₀ hK two_ne_zero
  refine ⟨K^2,hK.trans hK',fun i => ?_⟩
  have hi : 0 < (2:ℕ)^i := by positivity
  have hij : (2:ℕ)^i ≤ 2^(i+n) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_add_right i n)
  have ha : amp ν i ≤ K * amp ν (i+n) := by
    have he : ((2^i : ℕ) : ℝ) / (↑(2^(i+n) : ℕ) : ℝ) = ((2:ℝ)^n)⁻¹ := by
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, pow_add]
      field_simp
    have hb := hA (i+n) (2^i) hi hij
    rw [he] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right hD (amp_pos h.free _).le)
  have ha' : amp ν (i+n) ≤ K * amp ν i :=
    (Qualification.amplitude_antitone h.free hij).trans
      (le_mul_of_one_le_left (amp_pos h.free _).le hK)
  have hm : mass ν (i+n) ≤ K * mass ν i :=
    (Long.Outward.density_multiple h.free hi hij).trans
      (mul_le_mul_of_nonneg_right ((le_max_left ..).trans hM) (mass_pos h.free _).le)
  have hm' : mass ν i ≤ K * mass ν (i+n) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((le_max_right ..).trans hM)
      (mass_pos h.free (i+n)).le)
    unfold mass Fusion.A
    refine (div_le_div_of_nonneg_right (Threshold.boxSum_mono h.free hij)
      (by positivity : 0 ≤ ((2^i : ℕ) : ℝ)^3)).trans_eq ?_
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, pow_add (2:ℝ) i n]
    field_simp
  exact ⟨ha.trans (mul_le_mul_of_nonneg_right hK' (amp_pos h.free _).le),
    hm.trans (mul_le_mul_of_nonneg_right hK' (mass_pos h.free _).le),
    hm'.trans (mul_le_mul_of_nonneg_right hK' (mass_pos h.free _).le),
    shift_rate h.free ha hm, shift_rate h.free ha' hm'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split
