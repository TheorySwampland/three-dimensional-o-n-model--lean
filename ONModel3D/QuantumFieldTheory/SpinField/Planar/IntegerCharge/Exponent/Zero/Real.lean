module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Zero.Series
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Window.Moment

/-! The first two nonconstant coefficients are the two-point reading
and one quarter of the balanced fourth moment. The same real sequence
controls the entire negative axis. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Zero

open Scaling Scaling.Collision Scaling.FirstZero

theorem coeff {μ : FieldLaw 2} (hm : RegularLaw μ) {A : Source} (ha : Valid A) :
    ∃ d : ℕ → ℝ, (∀ k, 0 ≤ d k) ∧ d 0 = 1 ∧ d 1 = (pairing μ (A 1) (A 0)).re ∧
      d 2 = (fourPoint μ (fun _ => A 1) (fun _ => A 0)).re / 4 ∧
      (∀ k : ℕ, ((k : ℝ) + 1) * d (k+1) ≤ d 1 * d k) ∧
      ∀ u : ℝ, 0 < u → ∃ s : ℝ, HasSum (fun k => (-1 : ℝ)^k * (d k / u^k)) s ∧
        sourceValue μ A u = (s : ℂ) := by
  have hr (k : ℕ) : (coefficient μ A k).re = ‖coefficient μ A k‖ :=
    congrArg Complex.re (coeff_cast hm ha k)
  refine ⟨fun k => ‖coefficient μ A k‖, fun _ => norm_nonneg _, ?_, ?_, ?_,
    coeff_step hm ha, real_series hm ha⟩
  · simp [coefficient, moment]
  · refine (hr 1).symm.trans ?_
    simp [coefficient, pairing_eq]
  · have he : coefficient μ A 2 =
        fourPoint μ (fun _ => A 1) (fun _ => A 0) / ((4 : ℝ) : ℂ) := by
      rw [fourPoint_eq]
      norm_num [coefficient, Nat.factorial, List.replicate_succ]
    exact (hr 2).symm.trans (by rw [he, Complex.div_ofReal_re])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Zero
