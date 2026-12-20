module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.BinaryProduct

/-! Apply spin orthogonality in each copy at a fixed open-edge table,
continuity/scalar-variance/finite.md, lines 26–45. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Binary

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit (BoxConfig)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin

variable {l : ℕ}

private theorem one_copy (p : Index l) (W : Bits l → ℝ) :
    (∑ D : Bits l with allowed p D, W D) * (Fintype.card (BoxConfig l):ℝ) =
      ∑ σ : BoxConfig l, monomial p σ * ∑ D : Bits l, W D * character D σ := by
  rw [Finset.sum_filter, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun D _ => ?_
  have he := congrArg (W D * ·) (sum_character p D)
  rw [Finset.mul_sum] at he
  simp_rw [mul_left_comm (monomial p _) (W D)]
  rw [he]
  by_cases h : allowed p D <;> simp [h]

private theorem two_copies (p : Index l) (W : Bits l → Bits l → Bits l → ℝ) :
    (∑ D : Bits l with allowed p D, ∑ F : Bits l with allowed 0 F, ∑ ω, W D F ω) *
        (Fintype.card (BoxConfig l):ℝ)^2 =
      ∑ σ : BoxConfig l, ∑ τ : BoxConfig l, monomial p σ *
        ∑ D, ∑ F, ∑ ω, W D F ω * character D σ * character F τ := by
  have hf (D : Bits l) :
      (∑ F : Bits l with allowed 0 F, ∑ ω, W D F ω) * (Fintype.card (BoxConfig l):ℝ) =
        ∑ τ : BoxConfig l, ∑ F, (∑ ω, W D F ω) * character F τ := by
    simpa only [monomial_zero, one_mul] using one_copy 0 (fun F => ∑ ω, W D F ω)
  rw [sq, ← mul_assoc, Finset.sum_mul]
  simp_rw [hf]
  rw [one_copy]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  refine congrArg (monomial p σ * ·) (Finset.sum_congr rfl fun D _ =>
    Finset.sum_congr rfl fun F _ => Finset.sum_congr rfl fun ω _ => ?_)
  exact mul_right_comm _ _ _

theorem H_expand (β : ℝ) (l : ℕ) (p : Index l) (o : Bits l) :
    H β l p o * ((Fintype.card (BoxConfig l):ℝ)^2 * Real.cosh β ^ (2 * (bonds l).card)) =
      ∑ σ : BoxConfig l, ∑ τ : BoxConfig l, monomial p σ *
        ∏ e : ↥(bonds l), if o e then
          Real.exp (β * (monomial (term l e.val) σ + monomial (term l e.val) τ)) - 1
        else 1 := by
  let W (D F ω : Bits l) := if mask D F ω = o then
    mass (Real.tanh β) D * mass (Real.tanh β) F * Reveal.weight ((Real.tanh β)^2) ω else 0
  rw [H, ← mul_assoc, two_copies p W, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [masked_product, mul_assoc, mul_comm _ (Real.cosh β ^ (2 * (bonds l).card))]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Binary
end
