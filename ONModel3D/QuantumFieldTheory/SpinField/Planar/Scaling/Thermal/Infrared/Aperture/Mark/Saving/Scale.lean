module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Power
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A strict axial exponent yields regularity of the axial value
multiplied by the volume. To sum successive shells one keeps the
outermost radius fixed, so its comparison constant occurs only once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving

open StatisticalMechanics.PhaseDiagram
open Thermal.Length NonGaussian
open NonGaussian.Qualification (amplitude)

variable {D α L β : ℝ} {R : ℕ}

def axialMass (β : ℝ) (r : ℕ) : ℝ :=
  (r:ℝ)^3 * amplitude (XY.freeState β) r ^ 2

theorem axialMass_nonneg (β : ℝ) (r : ℕ) : 0 ≤ axialMass β r := by
  unfold axialMass
  positivity

private theorem square_cost {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (a b u : ℝ) :
    r^3 * (a * (t/r)^(3/2-u) * b)^2 =
      a^2 * (r/t)^(2*u) * (t^3 * b^2) := by
  have hp := div_pos ht hr
  rw [mul_pow,mul_pow,← Real.rpow_mul_natCast hp.le,
    show (3/2-u)*(↑(2:ℕ):ℝ) = (↑(3:ℕ):ℝ) + -(2*u) by push_cast; ring,
    Real.rpow_add hp,Real.rpow_natCast,Real.rpow_neg hp.le,← Real.inv_rpow hp.le,inv_div]
  field_simp

theorem axial_regular (hs : Strict D α L) (hβ : β ∈ Set.Icc (betaChi/2) betaChi)
    (hw : (R:ℝ)*m β ≤ D) : Charge.Regular (axialMass β) (2*α) (L^2) R := by
  intro r hr hrR
  have hp := (in_band hβ).1
  have he := (div_le_iff₀ (Ratio.amplitude_pos hp R)).mp (hs β hβ r R hr hrR hw)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Ratio.amplitude_pos hp r).le he 2)
    (show 0 ≤ (r:ℝ)^3 by positivity)).trans_eq
    (square_cost (Nat.cast_pos.mpr hr) (Nat.cast_pos.mpr (hr.trans hrR)) _ _ _)

theorem scale_constant {δ K U : ℝ} (hδ : 0 < δ) (hK : 0 < K) (hU : 0 < U) :
    ∃ A > (0:ℝ), K * U ≤ A ∧ (A+729*U) * (1/2:ℝ)^δ ≤ A := by
  let q := (1/2:ℝ)^δ
  have hq : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hδ
  let A := max (K*U) (729*U*q/(1-q))
  have h : K*U ≤ A := le_max_left ..
  refine ⟨A,(mul_pos hK hU).trans_le h,h,?_⟩
  have hh := (div_le_iff₀ (sub_pos.mpr hq)).mp (show 729*U*q/(1-q) ≤ A from le_max_right ..)
  change (A+729*U)*q ≤ A
  linarith only [hh]

theorem scale_sum {Y W : ℕ → ℝ} {δ K U A : ℝ}
    (hδ : 0 < δ) (hK : 0 < K) (hU : 0 < U) (hA : 0 < A)
    (hk : K * U ≤ A) (ha : (A+729*U) * (1/2:ℝ)^δ ≤ A)
    (hone : Y 1 ≤ K * W 1)
    (hs : ∀ n : ℕ, 2 ≤ n → Y n ≤ Y (n/2) + 729 * W (n/2))
    (hW : 0 ≤ W R) (h : Charge.Regular W δ U R)
    {n : ℕ} (hn : 1 ≤ n) (hnR : n ≤ R) :
    Y n ≤ A * ((n:ℝ)/R)^δ * W R := by
  have hR : 0 < (R:ℝ) := Nat.cast_pos.mpr (hn.trans hnR)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl|hn'
    · exact hone.trans ((mul_le_mul_of_nonneg_left (h 1 le_rfl hnR) hK.le).trans
        (by rw [← mul_assoc,← mul_assoc]; gcongr))
    have hi := ih (n/2) (by omega) (by omega) (by omega)
    have hx := h (n/2) (by omega) (by omega)
    have hp : ((↑(n/2:ℕ):ℝ)/R)^δ ≤ (1/2:ℝ)^δ * ((n:ℝ)/R)^δ := by
      rw [← Real.mul_rpow (by norm_num) (by positivity),← mul_div_assoc]
      apply Real.rpow_le_rpow (by positivity) _ hδ.le
      apply div_le_div_of_nonneg_right _ hR.le
      have : (2:ℝ) * (↑(n/2:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n 2
      linarith only [this]
    refine (hs n hn').trans ((add_le_add hi (mul_le_mul_of_nonneg_left hx
      (by norm_num : (0:ℝ) ≤ 729))).trans ?_)
    calc
      _ = (A+729*U) * ((↑(n/2:ℕ):ℝ)/R)^δ * W R := by ring
      _ ≤ (A+729*U) * ((1/2:ℝ)^δ * ((n:ℝ)/R)^δ) * W R := by gcongr
      _ ≤ _ := by rw [← mul_assoc]; gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving
end
