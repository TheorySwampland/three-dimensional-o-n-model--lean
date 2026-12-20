module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Odd
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Colour

/-! Binary edge weights and orthogonality of spin characters.
See continuity/scalar-variance/finite.md, lines 17–45. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Binary

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit (BoxConfig)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin

variable {l : ℕ}

def mass (t : ℝ) (D : Bits l) : ℝ := ∏ e : ↥(bonds l), if D e then t else 1

def character (D : Bits l) (η : BoxConfig l) : ℝ :=
   ∏ e : ↥(bonds l), if D e then monomial (term l e.val) η else 1

def allowed (p : Index l) (D : Bits l) : Prop :=
  ∀ η : BoxConfig l, monomial p η * character D η = 1

theorem allowed_pair (D : Bits l) (x y : Site) :
    allowed (atom l x + atom l y) D ↔ sourced D x y := Iff.rfl

theorem mass_nonneg {t : ℝ} (ht : 0 ≤ t) (D : Bits l) : 0 ≤ mass t D :=
  Finset.prod_nonneg fun _ _ => ite_nonneg ht zero_le_one

theorem character_abs (D : Bits l) (η : BoxConfig l) : |character D η| = 1 := by
  rw [character, Finset.abs_prod]
  exact Finset.prod_eq_one fun e _ => by split <;> simp [monomial_abs]

theorem character_multiply (D : Bits l) (σ τ : BoxConfig l) :
    character D (multiplySpins σ τ) = character D σ * character D τ := by
  rw [character, character, character, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun e _ => by split <;> simp [monomial_multiply]

theorem sum_character (p : Index l) (D : Bits l) :
    (∑ η : BoxConfig l, monomial p η * character D η) =
      if allowed p D then (Fintype.card (BoxConfig l):ℝ) else 0 := by
  by_cases h : allowed p D
  · rw [ite_eq_left h]
    simp only [h _, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [ite_eq_right h]
  obtain ⟨σ,hσ⟩ := not_forall.mp h
  let f (τ : BoxConfig l) := monomial p τ * character D τ
  have he : f σ * (∑ τ : BoxConfig l, f τ) = ∑ τ : BoxConfig l, f τ := by
    rw [Finset.mul_sum]
    refine Fintype.sum_bijective (multiplySpins σ) (multiplySpins_involutive σ).bijective
      _ _ (fun τ => ?_)
    rw [show f (multiplySpins σ τ) = f σ * f τ by
      unfold f
      rw [monomial_multiply, character_multiply]
      ac_rfl]
  exact (mul_eq_zero.mp (show (f σ - 1) * (∑ τ : BoxConfig l, f τ) = 0 by
    rw [sub_mul, he, one_mul, sub_self])).resolve_left (sub_ne_zero.mpr hσ)

def k (l : ℕ) (β : ℝ) : ℝ :=
  numerator (bonds l) (term l) (fun _ => β) 0 /
    (Real.cosh β ^ (bonds l).card * (Fintype.card (BoxConfig l):ℝ))

theorem k_pos (l : ℕ) (β : ℝ) : 0 < k l β :=
  div_pos (ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin.partition_pos _ _ _)
    (mul_pos (pow_pos (Real.cosh_pos _) _) (Nat.cast_pos.mpr Fintype.card_pos))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Binary
end
