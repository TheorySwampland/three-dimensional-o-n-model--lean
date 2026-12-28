module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Iteration

/-! The upper estimate of `xy-cft/uniqueness.md` (4). All readings are
taken at the same positive dose. The class of local words is chosen for
one fixed inner radius and the constants may depend on that radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Filter

/-- A fixed test has bounded mass after the inner normalization and the
comparison of the outer word with the two-point function at radius `S`. -/
def Pairing (F : ℝ → Set ℝ) (cov : ℝ → ℝ) : Prop :=
  ∃ K > (0 : ℝ), ∀ᶠ S : ℝ in atTop, ∀ B : ℝ, 0 ≤ B →
    (∀ v ∈ F S, |v| ≤ B) → |cov S| ≤ K * B

/-- One-sided heat budgets and fixed-order estimates for a class containing
the integrand of the selected dipole covariance. -/
def Control (cov : ℝ → ℝ) : Prop :=
  ∃ F M i, Hierarchy F M ∧ Pairing (F i) cov

/-- At an arbitrary positive loss the pointwise bound survives smearing. -/
theorem Control.estimate {cov : ℝ → ℝ} (h : Control cov) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ᶠ S : ℝ in atTop, |cov S| ≤ C * S ^ (-3 + ε) := by
  obtain ⟨F, M, i, hf, K, hK, hk⟩ := h
  obtain ⟨C, hC, hc⟩ := hf.decay i ε hε
  refine ⟨K * C, mul_pos hK hC, ?_⟩
  filter_upwards [hk, hc, eventually_gt_atTop 0] with S hs hl hS
  rw [mul_assoc]
  exact hs _ (by positivity) hl

/-- The exponent used against the infrared lower bound. -/
theorem upper {cov : ℝ → ℝ} (h : Control cov) :
    ∃ C > (0 : ℝ), ∀ᶠ S : ℝ in atTop, cov S ≤ C * S ^ (-(47 : ℝ)/16) := by
  obtain ⟨C, hC, hc⟩ := h.estimate (by norm_num : (0 : ℝ) < 1/16)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hc] with S hs
  rw [show -(47 : ℝ)/16 = -3 + 1/16 by norm_num]
  exact (le_abs_self _).trans hs

/-- Restrict the same-temperature covariance estimate to any fixed
dyadic progression, with the inner radius held fixed. -/
theorem dyadic_upper {COV : ℝ → ℝ → ℝ} {r R : ℝ} (_hr : 0 < r) (hR : 0 < R)
    (h : Control (COV r)) :
    ∃ C > (0 : ℝ), ∀ᶠ j : ℕ in atTop,
      COV r ((2 : ℝ)^j * R) ≤ C * ((2 : ℝ)^j * R) ^ (-(47 : ℝ)/16) := by
  obtain ⟨C, hC, hc⟩ := upper h
  have hs : Tendsto (fun j : ℕ => (2 : ℝ)^j * R) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const hR
  exact ⟨C, hC, hs.eventually hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
