module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Transfer.Core
import UniqueCFT.Entropy.MatrixTraceRestriction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A square-root density error controls all trace tests, including
after the auxiliary part of the amplitude has been discarded. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel

open Matrix WithLp Real
open scoped Matrix.Norms.L2Operator

variable {A E : Type} [Fintype A] [Fintype E] [DecidableEq A]

private theorem mixed_trace (G F : Matrix A E ℝ) (X : Matrix A A ℝ) :
    |((G * Fᵀ) * X).trace| ≤
      ‖X‖ * sqrt (∑ j, ∑ i, G i j ^ 2) * sqrt (∑ j, ∑ i, F i j ^ 2) := by
  let a : EuclideanSpace ℝ (E × A) := toLp 2 (fun i => (X * G) i.2 i.1)
  let b : EuclideanSpace ℝ (E × A) := toLp 2 (fun i => F i.2 i.1)
  have hinner : ((G * Fᵀ) * X).trace = inner ℝ b a := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, trace_mul_comm, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Fintype.sum_prod_type]
    simp [Matrix.trace, Matrix.mul_apply, a, b, mul_comm]
  have ha : ‖a‖ ≤ ‖X‖ * sqrt (∑ j, ∑ i, G i j ^ 2) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity),
      Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => UniqueCFT.Entropy.Mutual.sq_mulVec_le X (G.col j)
  have hb : ‖b‖ = sqrt (∑ j, ∑ i, F i j ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg b), EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  rw [hinner]
  exact (abs_real_inner_le_norm _ _).trans (hb ▸ (mul_le_mul_of_nonneg_left ha (norm_nonneg b)).trans_eq
    (mul_comm _ _))

theorem Close.gram (G F : Matrix A E ℝ)
    (hG : ∑ j, ∑ i, G i j ^ 2 = 1) (hF : ∑ j, ∑ i, F i j ^ 2 = 1) :
    Close (2 * sqrt (∑ j, ∑ i, (G i j - F i j) ^ 2)) (G * Gᵀ) (F * Fᵀ) := by
  intro X
  have he : G * Gᵀ - F * Fᵀ = (G - F) * Gᵀ + F * (G - F)ᵀ := by
    rw [transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  have h₁ := mixed_trace (G - F) G X
  have h₂ := mixed_trace F (G - F) X
  simp only [hG, hF, sqrt_one, mul_one, Matrix.sub_apply] at h₁ h₂
  rw [he, Matrix.add_mul, trace_add]
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

private theorem sqrt_sub_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (sqrt a - sqrt b) ^ 2 ≤ |a - b| := by
  have h (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≤ y) :
      (sqrt x - sqrt y) ^ 2 ≤ y - x := by
    nlinarith only [Real.sq_sqrt hx, Real.sq_sqrt hy,
      mul_nonneg (sqrt_nonneg x) (sub_nonneg.mpr (sqrt_le_sqrt hxy))]
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    exact h a b ha hb hab
  · rw [abs_of_nonneg (sub_nonneg.mpr hba), ← neg_sub (sqrt b) (sqrt a), neg_sq]
    exact h b a hb ha hba

theorem Close.sqrt_density {P Q : Matrix A E ℝ} {δ : ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (hQ : ∀ i j, 0 ≤ Q i j)
    (hp : ∑ j, ∑ i, P i j = 1) (hq : ∑ j, ∑ i, Q i j = 1)
    (h : (∑ j, ∑ i, |P i j - Q i j|) ≤ δ) :
    Close (2 * sqrt δ) (P.map sqrt * (P.map sqrt)ᵀ) (Q.map sqrt * (Q.map sqrt)ᵀ) := by
  apply (Close.gram (P.map sqrt) (Q.map sqrt) ?_ ?_).mono
  · exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt ((Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun i _ => sqrt_sub_sq (hP i j) (hQ i j)).trans h)) zero_le_two
  · simp only [Matrix.map_apply, Real.sq_sqrt (hP _ _), hp]
  · simp only [Matrix.map_apply, Real.sq_sqrt (hQ _ _), hq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel
end
