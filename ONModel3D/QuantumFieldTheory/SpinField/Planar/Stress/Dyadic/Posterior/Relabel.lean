module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Definition
public import Mathlib.Algebra.BigOperators.Fin

/-! Compatibility of the posterior with relabeling and signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory

variable {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype J]

variable {ν : ProbabilityMeasure Ω} {τ : Ω ≃ᵐ Ω} {f : I ≃ J}
    {S : I × Fin 2 → Ω → ℝ} {R : J × Fin 2 → Ω → ℝ}
    {V : I → Axis → Fin 2 → Ω → ℝ} {W : J → Axis → Fin 2 → Ω → ℝ}
    {y : I × Fin 2 → ℝ} {z : J × Fin 2 → ℝ}

/-- Relabel the positions without relabeling the two magnetic components. -/
theorem relabel_likelihood (hS : ∀ i j ω, R (f i, j) (τ ω) = S (i, j) ω)
    (hy : ∀ i j, z (f i, j) = y (i, j)) (ω : Ω) :
    likelihood R z (τ ω) = likelihood S y ω := by
  unfold likelihood
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← f.sum_comp]
  simp only [hy, hS]

theorem relabel_posterior (hτ : MeasurePreserving τ ν.toMeasure ν.toMeasure)
    (hS : ∀ i j ω, R (f i, j) (τ ω) = S (i, j) ω)
    (hy : ∀ i j, z (f i, j) = y (i, j)) {X Y : Ω → ℝ} {a : ℝ}
    (hX : ∀ ω, Y (τ ω) = a * X ω) :
    posterior ν R z Y = a * posterior ν S y X := by
  unfold posterior
  rw [← hτ.integral_comp' (fun ω => Y ω * likelihood R z ω),
    ← hτ.integral_comp' (likelihood R z)]
  simp only [hX, relabel_likelihood hS hy, mul_assoc, integral_const_mul, mul_div_assoc]

omit [Fintype I] [Fintype J] in
theorem relabel_score (hS : ∀ i j ω, R (f i, j) (τ ω) = S (i, j) ω)
    (hy : ∀ i j, z (f i, j) = y (i, j)) {a : Axis → ℝ}
    (hV : ∀ i b j ω, W (f i) b j (τ ω) = a b * V i b j ω)
    (i : I) (b : Axis) (ω : Ω) :
    score R W z (f i) b (τ ω) = a b * score S V y i b ω := by
  simp only [score, hS, hy, hV, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem relabel_mixed (hτ : MeasurePreserving τ ν.toMeasure ν.toMeasure)
    (hS : ∀ i j ω, R (f i, j) (τ ω) = S (i, j) ω)
    (hy : ∀ i j, z (f i, j) = y (i, j)) {a : Axis → ℝ}
    (hV : ∀ i b j ω, W (f i) b j (τ ω) = a b * V i b j ω) :
    ∀ (n : ℕ) (i : Fin n → I) (b : Fin n → Axis),
      mixed ν R W z n (f ∘ i) b = (∏ k, a (b k)) * mixed ν S V y n i b := by
  have hs := relabel_score hS hy hV
  have h₁ (i : I) (b : Axis) := relabel_posterior hτ hS hy (X := score S V y i b)
    (Y := score R W z (f i) b) (a := a b) (hs i b)
  have h₂ (i j : I) (b c : Axis) := relabel_posterior hτ hS hy
    (X := score S V y i b * score S V y j c)
    (Y := score R W z (f i) b * score R W z (f j) c) (a := a b * a c)
    (fun ω => by simp only [Pi.mul_apply, hs]; ring)
  have h₃ (i j k : I) (b c d : Axis) := relabel_posterior hτ hS hy
    (X := score S V y i b * score S V y j c * score S V y k d)
    (Y := score R W z (f i) b * score R W z (f j) c * score R W z (f k) d)
    (a := a b * a c * a d) (fun ω => by simp only [Pi.mul_apply, hs]; ring)
  rintro (_ | (_ | (_ | (_ | n)))) i b
  · simp [mixed]
  · simp [mixed]
  · rw [Fin.prod_univ_two (fun k => a (b k))]
    simp only [mixed, Function.comp_apply, h₁, h₂]
    ring
  · rw [Fin.prod_univ_three (fun k => a (b k))]
    simp only [mixed, Function.comp_apply, h₁, h₂, h₃]
    ring
  · simp [mixed]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
