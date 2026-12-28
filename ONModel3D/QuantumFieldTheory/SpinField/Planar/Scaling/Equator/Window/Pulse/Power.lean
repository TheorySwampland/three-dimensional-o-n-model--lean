module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exact exponent for the two four-step words. Adding a multiple
of the cube root of the arm length cancels the inhomogeneous term.
The resulting inequality applies to signed deficits at every real scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse

open Real

def exponent : ℝ := logb 2 (7 / 6)

theorem exponent_pos : 0 < exponent := logb_pos (by norm_num) (by norm_num)

theorem two_rpow_exponent : (2 : ℝ) ^ exponent = 7 / 6 :=
  rpow_logb (by norm_num) (by norm_num) (by norm_num)

theorem cube_root {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← rpow_mul_natCast hx]
  norm_num

private theorem factor : (7 / 6 : ℝ) < (2 : ℝ) ^ (1 / 3 : ℝ) := by
  by_contra! h
  have h' := pow_le_pow_left₀ (rpow_nonneg (by norm_num) _) h 3
  rw [cube_root (by norm_num)] at h'
  norm_num at h'

theorem exponent_lt : exponent < 1 / 3 :=
  (logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 7 / 6)).mpr
    factor

variable {B C R : ℝ} {f : ℝ → ℝ}

/-- Iterate only to the first scale at least R. The final point then
stays below twice R, where the uniform bound is still available. -/
private theorem propagate {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ u : ℝ, R ≤ u → u ≤ 2 * R → f u ≤ A * R ^ exponent)
    (hstep : ∀ u : ℝ, 0 < u → u < R → 7 * f u ≤ 6 * f (2 * u))
    (hR : 0 < R) {u : ℝ} (hu : 0 < u) (huR : u ≤ 2 * R) :
    f u ≤ A * u ^ exponent := by
  have hbase (x : ℝ) (h₁ : R ≤ x) (h₂ : x ≤ 2 * R) : f x ≤ A * x ^ exponent :=
    (hb x h₁ h₂).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow hR.le h₁ exponent_pos.le) hA)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (R / u) (by norm_num : (1 : ℝ) < 2)
  have hmul := (div_lt_iff₀ hu).mp hn
  clear hn
  induction n generalizing u with
  | zero =>
    rw [pow_zero, one_mul] at hmul
    exact hbase _ hmul.le huR
  | succ n ih =>
    rcases le_or_gt R u with hge | hlt
    · exact hbase _ hge huR
    rw [pow_succ, mul_assoc] at hmul
    have h := ih (mul_pos two_pos hu) (mul_le_mul_of_nonneg_left hlt.le two_pos.le) hmul
    rw [mul_rpow two_pos.le hu.le, two_rpow_exponent] at h
    linarith only [h, hstep u hu hlt]

/-- The constant is chosen before the profile. No lower bound on f or
limit of the secants as u tends to zero is needed. -/
theorem power_bound (hB : 0 ≤ B) (hC : 0 ≤ C) (hR : 0 < R) :
    ∃ A : ℝ, 0 < A ∧ ∀ f : ℝ → ℝ, (∀ u : ℝ, 0 < u → f u ≤ B) →
      (∀ u : ℝ, 0 < u → u < R →
        7 * f u ≤ 6 * f (2 * u) + C * u ^ (1 / 3 : ℝ)) →
      ∀ u : ℝ, 0 < u → f u ≤ A * u ^ exponent := by
  have hden : 0 < 6 * (2 : ℝ) ^ (1 / 3 : ℝ) - 7 := by linarith only [factor]
  let K := C / (6 * (2 : ℝ) ^ (1 / 3 : ℝ) - 7)
  have hK : 0 ≤ K := div_nonneg hC hden.le
  have he : K * (6 * (2 : ℝ) ^ (1 / 3 : ℝ) - 7) = C := div_mul_cancel₀ _ hden.ne'
  let A := (B + K * (2 * R) ^ (1 / 3 : ℝ) + 1) / R ^ exponent
  have hA : 0 < A := by unfold A; positivity
  have hbase : B + K * (2 * R) ^ (1 / 3 : ℝ) + 1 = A * R ^ exponent :=
    (div_mul_cancel₀ _ (rpow_pos_of_pos hR _).ne').symm
  refine ⟨A, hA, fun f hb hstep u hu => ?_⟩
  by_cases hge : R ≤ u
  · have hB' : B ≤ A * R ^ exponent := by
      rw [← hbase]
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) zero_le_one
    exact (hb u hu).trans (hB'.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow hR.le hge exponent_pos.le) hA.le))
  let g (v : ℝ) := f v + K * v ^ (1 / 3 : ℝ)
  have hg (v : ℝ) (hv : 0 < v) (hvR : v < R) : 7 * g v ≤ 6 * g (2 * v) := by
    unfold g
    rw [mul_rpow two_pos.le hv.le]
    have hcost := congrArg (fun x : ℝ => x * v ^ (1 / 3 : ℝ)) he
    linarith only [hstep v hv hvR, hcost]
  have hgb (v : ℝ) (h₁ : R ≤ v) (h₂ : v ≤ 2 * R) : g v ≤ A * R ^ exponent := by
    rw [← hbase]
    exact le_add_of_le_of_nonneg (add_le_add (hb v (hR.trans_le h₁))
      (mul_le_mul_of_nonneg_left (rpow_le_rpow (hR.le.trans h₁) h₂ (by norm_num)) hK))
      zero_le_one
  have huR : u ≤ 2 * R := by linarith only [lt_of_not_ge hge, hR]
  exact (le_add_of_nonneg_right (mul_nonneg hK (rpow_nonneg hu.le _))).trans
    (propagate hA.le hgb hg hR hu huR)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse
end
