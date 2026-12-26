module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Magnetic.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Record.Ordinary
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The charge amplitude is antitone. A uniform bound at a mass record
therefore controls the entire charge history a bounded number of steps
earlier. The magnetic density normalization uses the same dyadic mesh. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Magnetic

open Critical Critical.Interaction NonGaussian Scaling Scaling.Collision Filter QFTInfra.Foundation
open Long.Range Harmonic.Magnetic

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}

private theorem before {b : ℕ → ℝ} (hb : ∀ r, 0 < b r) (hm : Antitone b)
    {ρ C : ℝ} (hρ : 0 ≤ ρ) (hC : 1 ≤ C) {i j K : ℕ} (hi : i ≤ j) (hj : j ≤ i + K)
    (h : Charge.Regular b (-ρ) C (2 ^ j)) :
    Charge.Regular b (-ρ) ((2 : ℝ) ^ ρ * (((2 : ℝ) ^ K) ^ ρ * C)) (2 ^ i) := by
  have ht : (2 : ℝ) ^ j / 2 ^ i ≤ 2 ^ K := by
    rw [div_le_iff₀ (by positivity), mul_comm, ← pow_add]
    exact pow_le_pow_right₀ one_le_two hj
  have hc := (dyadicWeight_le_weight b ρ j).trans ((regular_iff_weight (by positivity)).mp h)
  have ha := hm (Nat.pow_le_pow_right (by decide : 0 < 2) hi)
  have hu := hc.trans (mul_le_mul_of_nonneg_left ha (zero_le_one.trans hC))
  have hn := (hb _).le.trans (self_le_dyadicWeight b ρ j)
  apply (regular_iff_weight (by positivity)).mpr
  refine (weight_le_dyadicWeight hb hm hρ i).trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((dyadicWeight_scale b ρ hi).trans
    (mul_le_mul (Real.rpow_le_rpow (by positivity) ht hρ) hu hn (by positivity))) (by positivity)

/-- A uniform charge record bound at every dyadic radius. -/
theorem wide (h : Magnetic ν S z μ Δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i : ℕ, Charge.Regular (Qualification.amplitude ν) (-(11 / 4)) C (2 ^ i) := by
  have hρ : (0 : ℝ) ≤ 11 / 4 := by norm_num
  obtain ⟨K,hK⟩ := h.mass.near_record (show 11 / 8 < 3 - 2 * Δ by linarith only [h.small])
  obtain ⟨C,hC,hc⟩ := Growth.History.regular h.free (p := 11 / 8) (ρ := 11 / 4)
    (by norm_num) hρ (by norm_num) (by norm_num)
  refine ⟨(2 : ℝ) ^ (11 / 4 : ℝ) * (((2 : ℝ) ^ K) ^ (11 / 4 : ℝ) * C), ?_,fun i => ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow one_le_two hρ)
      (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (one_le_pow₀ one_le_two) hρ) hC)
  · obtain ⟨j,hi,hj,hr⟩ := hK i
    exact before (Qualification.amplitude_pos h.free) (Qualification.amplitude_antitone h.free)
      hρ hC hi hj (hc j hr)

theorem density (h : Magnetic ν S z μ Δ) :
    ∃ L U : ℝ, 0 < L ∧ 0 < U ∧ ∀ᶠ i : ℕ in atTop,
      L ≤ (z (mesh i)).val ^ 2 * Fusion.A ν (2 ^ i) ∧
      (z (mesh i)).val ^ 2 * Fusion.A ν (2 ^ i) ≤ U :=
  Fusion.density_bounds_at h.toRegular h.grid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Magnetic
