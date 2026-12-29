module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Rows
public import Mathlib.Analysis.InnerProductSpace.Positive
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Basis
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! # The power movement bound for finite-dimensional positive contractions -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency

open scoped Matrix.Norms.L2Operator

theorem reflected_coeff_norm (P : Polynomial ℂ) (j : ℕ) :
    ‖(reflected P).coeff j‖ = ‖P.coeff j‖ := by
  rw [reflected_coeff, norm_star]

/-- Conjugating the coefficients preserves the Lipschitz bound on the real interval. -/
theorem reflected_lipschitz (P : Polynomial ℂ) {K : ℝ}
    (hP : ∀ x ∈ Set.Icc (0 : ℝ) (4/3), ∀ z ∈ Set.Icc (0 : ℝ) (4/3),
      ‖P.eval (x : ℂ) - P.eval (z : ℂ)‖ ≤ K * |x - z|) :
    ∀ x ∈ Set.Icc (0 : ℝ) (4/3), ∀ z ∈ Set.Icc (0 : ℝ) (4/3),
      ‖(reflected P).eval (x : ℂ) - (reflected P).eval (z : ℂ)‖ ≤ K * |x - z| := by
  intro x hx z hz
  simpa only [reflected_real, ← star_sub, norm_star] using hP x hx z hz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℂ E]

theorem leftError_bound (A : E →L[ℂ] E) (hp : A.IsPositive) (hn : ‖A‖ ≤ 1)
    (P : Polynomial ℂ) {N L : ℕ} (hN : P.natDegree ≤ N) (hNL : N ≤ L)
    {K : ℝ} (hK : 0 ≤ K)
    (hP : ∀ x ∈ Set.Icc (0 : ℝ) (4/3), ∀ z ∈ Set.Icc (0 : ℝ) (4/3),
      ‖P.eval (x : ℂ) - P.eval (z : ℂ)‖ ≤ K * |x - z|)
    (X : E →L[ℂ] E) :
    ‖leftError P N L A X‖ ≤
      2 * (3/4 : ℝ) ^ (L - N) * ‖X‖ * (∑ j ∈ Finset.range (N + 1), ‖P.coeff j‖) +
      2 * K * ‖X‖ * (1 / ((L : ℝ) + 1)) := by
  obtain ⟨a, ha, Φ, hΦ, hA⟩ := basis A hp hn
  have hmap : Φ (leftError P N L A X) = leftError P N L (Φ A) (Φ X) :=
    map_leftError P N L A X Φ.toAlgEquiv.toAlgHom
  rw [← hΦ (leftError P N L A X), hmap, hA]
  simpa only [hΦ X] using leftError_matrix_bound a ha P hN hNL hK hP (Φ X)

theorem rightError_bound (A : E →L[ℂ] E) (hp : A.IsPositive) (hn : ‖A‖ ≤ 1)
    (P : Polynomial ℂ) {N L : ℕ} (hN : P.natDegree ≤ N) (hNL : N ≤ L)
    {K : ℝ} (hK : 0 ≤ K)
    (hP : ∀ x ∈ Set.Icc (0 : ℝ) (4/3), ∀ z ∈ Set.Icc (0 : ℝ) (4/3),
      ‖P.eval (x : ℂ) - P.eval (z : ℂ)‖ ≤ K * |x - z|)
    (X : E →L[ℂ] E) :
    ‖rightError P N L A X‖ ≤
      2 * (3/4 : ℝ) ^ (L - N) * ‖X‖ * (∑ j ∈ Finset.range (N + 1), ‖P.coeff j‖) +
      2 * K * ‖X‖ * (1 / ((L : ℝ) + 1)) := by
  have hdegree : (reflected P).natDegree ≤ N := Polynomial.natDegree_map_le.trans hN
  rw [← star_leftError P N L hp.isSelfAdjoint X, norm_star]
  simpa only [reflected_coeff_norm, norm_star X] using
    leftError_bound A hp hn (reflected P) hdegree hNL hK (reflected_lipschitz P hP) (star X)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency
end
