module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Density

/-! # Twelfth moments control the first finite difference of a Gaussian integral -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology


open StatisticalMechanics.FixedCenter.Five

namespace Difference

variable {I : Type} [Fintype I] {ℓ F : ℝ}

def envelope (ℓ : ℝ) (x z y : I × Fin 2 → ℝ) : ℝ :=
  1 + twelfth x + twelfth (step ℓ x z) + twelfth (y - x)

theorem envelope_nonneg (ℓ : ℝ) (x z y : I × Fin 2 → ℝ) :
    0 ≤ envelope ℓ x z y :=
  add_nonneg (add_nonneg (add_nonneg zero_le_one (twelfth_nonneg _)) (twelfth_nonneg _))
    (twelfth_nonneg _)

private theorem sq_le {J : Type} [Fintype J] (x : J → ℝ) (i : J) {t : ℝ}
    (ht : 1 + twelfth x ≤ t) : x i ^ 2 ≤ Real.sqrt t := by
  have h := twelfth_nonneg x
  apply (Real.le_sqrt (sq_nonneg _) (by linarith)).mpr
  by_cases hi : x i ^ 2 ≤ 1
  · exact (pow_le_one₀ (sq_nonneg _) hi).trans (by linarith)
  have he : (x i ^ 2) ^ 2 ≤ (x i ^ 2) ^ 6 :=
    pow_le_pow_right₀ (le_of_not_ge hi) (by decide)
  rw [← pow_mul (x i) 2 6] at he
  exact he.trans ((Finset.single_le_sum (f := fun j => x j ^ 12)
    (fun _ _ => by positivity) (Finset.mem_univ i)).trans (by unfold twelfth at ht; linarith))

private theorem variation_le (hℓ : 1 ≤ ℓ) (x z y : I × Fin 2 → ℝ) :
    ℓ * (Heat.pdf 1 x y - Heat.pdf 1 z y) ≤
      Heat.pdf 1 x y * (2 * dimension I * Real.sqrt (envelope ℓ x z y)) := by
  refine (pdf_sub hℓ x z y).trans (mul_le_mul_of_nonneg_left ?_ (Heat.pdf_nonneg _ _ _))
  have hd := twelfth_nonneg (step ℓ x z)
  have he := twelfth_nonneg (y - x)
  have hx := twelfth_nonneg x
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => add_le_add
      (sq_le (step ℓ x z) i (show 1 + twelfth (step ℓ x z) ≤ envelope ℓ x z y by unfold envelope; linarith))
      (sq_le (y - x) i (show 1 + twelfth (y - x) ≤ envelope ℓ x z y by unfold envelope; linarith)))).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, dimension]
  linarith [Real.sqrt_nonneg (envelope ℓ x z y)]

def Majorized (F : ℝ) (f : (I × Fin 2 → ℝ) → ℝ) : Prop :=
  ∀ x y, (f y)^2 ≤ F^2 * (1 + twelfth x + twelfth (y - x))

variable {f : (I × Fin 2 → ℝ) → ℝ}

private theorem one_side (hℓ : 1 ≤ ℓ) (hF : 0 ≤ F) (hf : Majorized F f)
    (x z y : I × Fin 2 → ℝ) :
    ℓ * (Heat.pdf 1 x y - Heat.pdf 1 z y) * |f y| ≤
      Heat.pdf 1 x y * (2 * dimension I * F * envelope ℓ x z y) := by
  have ht := envelope_nonneg ℓ x z y
  have hu : |f y| ≤ F * Real.sqrt (envelope ℓ x z y) := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs, mul_pow, Real.sq_sqrt ht]
    refine (hf x y).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    unfold envelope
    linarith [twelfth_nonneg (step ℓ x z)]
  have hd := dimension_pos I
  refine (mul_le_mul (variation_le hℓ x z y) hu (abs_nonneg _)
    (mul_nonneg (Heat.pdf_nonneg _ _ _) (by positivity))).trans_eq ?_
  linear_combination Heat.pdf 1 x y * (2 * dimension I * F) * (Real.sq_sqrt ht)

theorem two_sides (hℓ : 1 ≤ ℓ) (hF : 0 ≤ F) (hf : Majorized F f)
    (x z y : I × Fin 2 → ℝ) :
    |ℓ * (Heat.pdf 1 x y * f y - Heat.pdf 1 z y * f y)| ≤
      Heat.pdf 1 x y * (2 * dimension I * F * envelope ℓ x z y) +
      Heat.pdf 1 z y * (2 * dimension I * F * envelope ℓ z x y) := by
  have hd := dimension_pos I
  have he (u v : I × Fin 2 → ℝ) :
      0 ≤ Heat.pdf 1 u y * (2 * dimension I * F * envelope ℓ u v y) :=
    mul_nonneg (Heat.pdf_nonneg _ _ _) (mul_nonneg (by positivity) (envelope_nonneg _ _ _ _))
  rw [← sub_mul, ← mul_assoc, abs_mul, abs_eq_max_neg, max_mul_of_nonneg _ _ (abs_nonneg _)]
  refine max_le ((one_side hℓ hF hf x z y).trans (le_add_of_nonneg_right (he z x))) ?_
  rw [← mul_neg, neg_sub]
  exact (one_side hℓ hF hf z x y).trans (le_add_of_nonneg_left (he x z))

end Difference

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid
end
