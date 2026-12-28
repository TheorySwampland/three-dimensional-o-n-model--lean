module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Mix.Spectral
import Mathlib.Tactic.Ring

/-! Spectral target matrices for the strip edges. The moving frequency
and the taper are kept separate. At the pole the upper-edge target is
zero, in agreement with the absence of a zero-energy component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Mix

open Complex MeasureTheory

def lowerMatrix (σ : Measure ℝ) (w ψ : ℝ → ℝ) (s c u : ℝ) : Entries :=
  (1 - u^2)^8 • spectral σ w ψ I (s + bottom c u)

def upperMatrix (σ : Measure ℝ) (w ψ : ℝ → ℝ) (s c r : ℝ) : Entries :=
  if r = c then 0 else (2 * height r)^8 • spectral σ w ψ (-I) (s + top c r)

variable {σ : Measure ℝ} {w ψ : ℝ → ℝ} {M B : ℝ}
    (hs : Spectrum σ w) (hp : Continuous ψ) (hm : ∀ x, |ψ x| ≤ M)

include hs

theorem mass_shift (s t : ℝ) :
    square σ w s * Real.exp (mode (profile σ w) s t) = square σ w (s+t) := by
  have he : mode (profile σ w) s t =
      Real.log (square σ w (s+t)) - Real.log (square σ w s) := by
    rw [mode, profile, profile]
    ring
  rw [he, Real.exp_sub, Real.exp_log (hs.square_pos _), Real.exp_log (hs.square_pos _),
    mul_div_cancel₀ _ (hs.square_pos _).ne']

include hp hm

private theorem tapered (hB : 0 ≤ B) (s t : ℝ) (e : ℂ) (z : Row) :
    contract z (B • spectral σ w ψ e (s+t)) ≤ square σ w s *
      (B * Real.exp (mode (profile σ w) s t) * gram e (posterior σ w ψ (s+t)) M z) := by
  rw [spectral_eq hs hp hm, contract_smul, contract_smul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (contract_le z e (p := posterior σ w ψ (s+t)) (square_bound hs hm (s+t)))
      (hs.square_pos _).le) hB).trans_eq ?_
  rw [← mass_shift hs s t]
  ring

theorem lowerMatrix_le (s c u : ℝ) (z : Row) :
    contract z (lowerMatrix σ w ψ s c u) ≤ square σ w s *
      (diameterNorm (profile σ w) s c u * gram I (posterior σ w ψ (s + bottom c u)) M z) :=
  tapered hs hp hm (by positivity : 0 ≤ (1 - u^2)^8) s (bottom c u) I z

theorem upperMatrix_le (s c r : ℝ) (z : Row) :
    contract z (upperMatrix σ w ψ s c r) ≤ square σ w s *
      (arcNorm (profile σ w) s c r * gram (-I) (posterior σ w ψ (s + top c r)) M z) := by
  by_cases h : r = c
  · simp [upperMatrix, arcNorm, h, contract]
  rw [upperMatrix, arcNorm, ite_eq_right h, ite_eq_right h]
  exact tapered hs hp hm (by positivity) s (top c r) (-I) z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Mix
end
