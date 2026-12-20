module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.BinaryTone

/-! Evaluate a colouring test under the two independent plus boxes.
See continuity/scalar-variance/finite.md, equations (4)–(5). -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Binary

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit (BoxConfig)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin

variable {l : ℕ} {β : ℝ}

theorem tone_test (β : ℝ) (p : Index l) (F : BoxConfig l → ℝ) :
    (∑ o : Bits l, ∑ η, F η * tone β o p η) =
      ∑ σ : BoxConfig l, ∑ τ : BoxConfig l,
        F (multiplySpins σ τ) * monomial p σ * boltzmann (bonds l) (term l) (fun _ => β) σ *
          boltzmann (bonds l) (term l) (fun _ => β) τ := by
  have he (o : Bits l) : (∑ η, F η * tone β o p η) =
      ∑ σ : BoxConfig l, ∑ τ : BoxConfig l,
        F (multiplySpins σ τ) * monomial p σ * K β o σ τ := by
    simp only [tone, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    refine Fintype.sum_bijective (multiplySpins σ) (multiplySpins_involutive σ).bijective
      _ _ fun η => ?_
    rw [multiplySpins_involutive σ η, mul_assoc]
  simp_rw [he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun τ _ => by rw [← Finset.mul_sum, sum_K, ← mul_assoc]

theorem tone_pair (β : ℝ) (l : ℕ) (x y : Site) :
    (∑ o : Bits l, ∑ η, monomial (atom l x) η * tone β o (atom l x + atom l y) η) =
      numerator (bonds l) (term l) (fun _ => β) (atom l y) *
      numerator (bonds l) (term l) (fun _ => β) (atom l x) := by
  rw [tone_test, numerator, numerator, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  rw [monomial_multiply, monomial_add, mul_mul_mul_comm (monomial (atom l x) σ),
    ← sq, ← sq_abs, monomial_abs, one_pow, one_mul]
  ac_rfl

theorem clusters_tone (hb : 0 ≤ β) (l : ℕ) (x y : Site) (A : Set (Bits l)) :
    (clusters β l x y).real A =
      (∑ o : Bits l with o ∈ A, ∑ η, tone β o (atom l x + atom l y) η) /
        (numerator (bonds l) (term l) (fun _ => β) 0)^2 := by
  rw [clusters_real hb, Finset.sum_div]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [tone_sum, k, div_pow, div_div_eq_mul_div, mul_pow, ← pow_mul,
    Nat.mul_comm (bonds l).card 2, mul_comm (Real.cosh β ^ (2 * (bonds l).card))]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Binary
end
