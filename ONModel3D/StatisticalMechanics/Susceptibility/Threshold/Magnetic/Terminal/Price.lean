module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Single
import Mathlib.Tactic.FieldSimp

/-! Cost of the two separated predictions. The magnetic weight on the
odd factor cancels the intermediate axial ratio exactly. The change in
spatial scale costs one power of the enlargement, so any exponent
strictly above one on the centered even factor suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Terminal

open MeasureTheory Filter QuantumFieldTheory.SpinField
open Planar.Stress.Fixed.Construction.Displacement.Fold
open Planar.Stress.Fixed.Construction.Displacement.Odd (width width_ge)
open Direction (Growth weight_mul weight_self weight_nonneg)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {β M p η : ℝ}

private theorem small (hp : 1 < p) (hη : 0 < η) (R : ℝ) (d : ℕ) :
    ∃ j : ℕ, let z := width d ^ j
      R * (output z:ℝ) * (1/(z:ℝ))^p ≤ η := by
  have hd : 1 < (width d:ℝ) := by exact_mod_cast (show 1 < width d from width_ge d)
  have hx := (tendsto_rpow_atTop (sub_pos.mpr hp)).comp (tendsto_pow_atTop_atTop_of_one_lt hd)
  obtain ⟨j,hj⟩ := (hx.eventually_ge_atTop (R * ((17*dilation:ℕ):ℝ)/η)).exists
  let z := width d ^ j
  have hz : 0 < (z:ℝ) := by unfold z; have := width_ge d; positivity
  have hh : R * ((17*dilation:ℕ):ℝ)/η ≤ (z:ℝ)^(p-1) := by
    simpa only [z, Nat.cast_pow, Function.comp_apply] using hj
  refine ⟨j,?_⟩
  change R * (output z:ℝ) * (1/(z:ℝ))^p ≤ η
  rw [show R * (output z:ℝ) * (1/(z:ℝ))^p = R * ((17*dilation:ℕ):ℝ) / (z:ℝ)^(p-1) by
    rw [output, Nat.cast_mul, one_div, Real.inv_rpow hz.le, Real.rpow_sub hz, Real.rpow_one]
    have := Real.rpow_pos_of_pos hz p
    field_simp]
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hz _),mul_comm η]
  exact (div_le_iff₀ hη).mp hh

variable [NonGaussian.IsBoundaryPhase β]

theorem enlarge (hν : IsFreeBoundaryState β ν) (hM : Growth ν M)
    {r k : ℕ} (hr : 0 < r) (hk : 0 < k) (s : ℕ) :
    Direction.weight ν false (k*r) s ≤ M * (k:ℝ)^(7/4:ℝ) * Direction.weight ν false r s := by
  have h := hM.bound false r r (k*r) hr (Nat.le_mul_of_pos_left _ hk)
  rw [weight_self hν false hr,Nat.cast_mul,mul_div_cancel_right₀ _
    (Nat.cast_pos.mpr hr : 0 < (r:ℝ)).ne'] at h
  have he := mul_le_mul_of_nonneg_right h (weight_nonneg ν false (k*r) s)
  rwa [one_mul,mul_assoc,weight_mul hν false r s (Nat.mul_pos hk hr)] at he

private theorem scales (hν : IsFreeBoundaryState β ν) (hM : Growth ν M)
    {z r : ℕ} (hz : 0 < z) (hr : 0 < r) (s : ℕ) :
    Direction.weight ν true (output z*r) s * Direction.weight ν false (3*r) (height z r) ≤
      (M * (17:ℝ)^(7/4:ℝ) * (M * (3:ℝ)^(7/4:ℝ))) *
        (output z:ℝ) * Direction.weight ν true r s := by
  let t := height z r
  have ht : 0 < t := lt_of_lt_of_le (by omega) (height_lower hz r)
  have ho : output z*r = 17*t := by rw [← height_output]; unfold t; omega
  have h := mul_le_mul_of_nonneg_right (enlarge hν hM ht (by decide : 0 < 17) s)
    (weight_nonneg ν false (3*r) t)
  rw [mul_assoc _ (Direction.weight ..),mul_comm (Direction.weight ν false t s),weight_mul hν false _ _ ht] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left
    (enlarge hν hM hr (by decide : 0 < 3) s) (by have := hM.pos; positivity))
  rw [← ho, Nat.cast_ofNat, Nat.cast_ofNat] at h'
  have hw (u : ℕ) : Direction.weight ν true u s = (u:ℝ)/s * Direction.weight ν false u s := by
    simp [Direction.weight]
  rw [hw,hw,Nat.cast_mul,mul_assoc]
  exact (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ (output z:ℝ)*r/s)).trans_eq (by ring)

theorem shrink (hν : IsFreeBoundaryState β ν) (hM : Growth ν M) (hp : 1 < p)
    (hη : 0 < η) (d : ℕ) {U F T : ℝ} (hu : 0 < U) (hf : 0 < F) (ht : 0 < T) :
    ∃ j : ℕ, let z := width d ^ j
      ∀ r s : ℕ, 0 < r → ∀ A : ℝ, 0 < A →
        2 * (A * Direction.weight ν true (output z*r) s *
          (U * (F * Direction.weight ν false (3*r) (height z r) * (T * (1/(z:ℝ))^p)))) ≤
          A * Direction.weight ν true r s * η := by
  let R := 2 * U * F * T * (M * (17:ℝ)^(7/4:ℝ) * (M * (3:ℝ)^(7/4:ℝ)))
  obtain ⟨j,hj⟩ := small hp hη R d
  refine ⟨j,?_⟩
  intro z r s hr A hA
  have hz : 0 < z := by unfold z; have := width_ge d; positivity
  have h := mul_le_mul_of_nonneg_left (scales hν hM hz hr s)
    (by positivity : 0 ≤ 2 * A * U * F * T * (1/(z:ℝ))^p)
  change R * (output z:ℝ) * (1/(z:ℝ))^p ≤ η at hj
  have h' := mul_le_mul_of_nonneg_left hj (mul_nonneg hA.le (weight_nonneg ν true r s))
  unfold R at h'
  linarith only [h,h']

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Terminal
end
