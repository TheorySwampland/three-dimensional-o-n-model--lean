module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Mix.Matrix
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Band
import Mathlib.Tactic.Ring

/-! Integral Gram matrices at the two signs of frequency. Their
entries use the measured axis spectrum and the same two real windows
without any supplied bound for the normalized posterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Mix

open Complex MeasureTheory
open scoped ComplexConjugate

def amplitudes (e : ℂ) (t : ℝ) : Row := original e + t • cutoff e

def spectral (σ : Measure ℝ) (w ψ : ℝ → ℝ) (e : ℂ) (s : ℝ) : Entries := fun k =>
  ∫ x, w (s + Real.log x) •
    rank (amplitudes e (ψ (s + Real.log x))) (amplitudes e (ψ (s + Real.log x))) k ∂σ

private theorem expand (e : ℂ) (t b : ℝ) (k : Index) :
    b • rank (amplitudes e t) (amplitudes e t) k =
      b • rank (original e) (original e) k +
        (b*t) • (rank (original e) (cutoff e) k + rank (cutoff e) (original e) k) +
        (b*t^2) • rank (cutoff e) (cutoff e) k := by
  simp only [rank, amplitudes, Pi.add_apply, Pi.smul_apply, Complex.real_smul, map_add,
    map_mul, conj_ofReal, ofReal_mul, ofReal_pow]
  ring

variable {σ : Measure ℝ} {w ψ : ℝ → ℝ} {M : ℝ}
    (hs : Spectrum σ w) (hp : Continuous ψ) (hm : ∀ x, |ψ x| ≤ M)

include hs hm

theorem moment_bound (s : ℝ) : |posterior σ w ψ s| ≤ M := by
  rw [posterior, abs_div, abs_of_pos (hs.square_pos s), div_le_iff₀ (hs.square_pos s),
    square, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((hs.finite s).const_mul M) (ae_of_all _ fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (hs.positive _), Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (hm _) (hs.positive _).le

theorem square_bound (s : ℝ) : posterior σ w (fun y => ψ y ^ 2) s ≤ M^2 := by
  have hh (x) : |ψ x ^ 2| ≤ M^2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.mpr ((hm _).trans (le_abs_self _))
  exact (le_abs_self _).trans (moment_bound hs hh s)

include hp

private theorem integrable (s : ℝ) :
    Integrable (fun x => w (s + Real.log x) * ψ (s + Real.log x)) σ :=
  (hs.finite s).mul_bdd (hp.measurable.comp
    (measurable_const.add Real.measurable_log)).aestronglyMeasurable
    (ae_of_all _ fun _ => (Real.norm_eq_abs _).trans_le (hm _))

theorem spectral_eq (e : ℂ) (s : ℝ) :
    spectral σ w ψ e s = square σ w s • matrix e (posterior σ w ψ s)
      (posterior σ w (fun y => ψ y ^ 2) s) := by
  have hh (x) : |ψ x ^ 2| ≤ M^2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.mpr ((hm _).trans (le_abs_self _))
  have h₀ := hs.finite s
  have h₁ := integrable hs hp hm s
  have h₂ := integrable (ψ := fun y => ψ y ^ 2) hs (hp.pow 2) hh s
  have hn := (hs.square_pos s).ne'
  funext k
  simp only [spectral, expand, matrix, Pi.add_apply, Pi.smul_apply]
  rw [integral_add ((h₀.smul_const _).fun_add (h₁.smul_const _)) (h₂.smul_const _),
    integral_add (h₀.smul_const _) (h₁.smul_const _), integral_smul_const,
    integral_smul_const, integral_smul_const]
  simp only [posterior, smul_add, smul_smul, mul_div_cancel₀ _ hn]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Mix
end
