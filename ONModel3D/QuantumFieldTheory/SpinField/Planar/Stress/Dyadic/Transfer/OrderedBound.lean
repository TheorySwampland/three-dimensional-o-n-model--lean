module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Rate

/-! A uniform polynomial bound for both ordered derivatives.
Each noncoincident row is an ordinary mixed derivative for the
driven velocities. Coincidence contributes one or two rate terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain.Variation

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Posterior

variable {I Ω : Type} [Fintype I] [TopologicalSpace Ω] [MeasurableSpace Ω]
    {x : I → Point 2} {S : I × Fin 2 → Ω → ℝ} {V : I → Label → Fin 2 → Ω → ℝ}
    {h : WindowData x S V} {ν : ProbabilityMeasure Ω} {c B : ℝ}

namespace Acceleration

def crossCost (c B : ℝ) :=
  rateCost c B 2 + scoreCost c B 2 + rateCost c B 1 * scoreCost c B 1

def orderedCost (c B : ℝ) :=
  mixedCost c B + rateCost c B 1 + 2 * crossCost c B

theorem crossCost_pos (hc : 0 < c) (hB : 1 ≤ B) : 0 < crossCost c B :=
  add_pos (add_pos (rateCost_pos hc hB 2) (scoreCost_pos hc hB 2))
    (mul_pos (rateCost_pos hc hB 1) (scoreCost_pos hc hB 1))

theorem orderedCost_pos (hc : 0 < c) (hB : 1 ≤ B) : 0 < orderedCost c B :=
  add_pos (add_pos (mixedCost_pos hc hB) (rateCost_pos hc hB 1))
    (mul_pos two_pos (crossCost_pos hc hB))

variable (U : Acceleration h) (hc : 0 < c) (hB : 1 ≤ B)
    (hS : ∀ u, Controlled ν c B (S u))
    (hd : ∀ i a j, Controlled ν c B (h.drive i (probe a) j))
    (hu : ∀ i a b j, Controlled ν c B (U.change i a b j))

include hc hB hS hd hu

theorem rateCross_bound (y : I × Fin 2 → ℝ) (i j : I) (a b d : Label) :
    |U.rateCross ν y i j a b d| ≤ crossCost c B * size y ^ 3 := by
  have hm (u) := (hS u).measurable
  have hx := U.rate_bound hc hB hS hd hu y i a b
  have hy := score_bound (V := h.driven) hc hB hS hd y j d
  have hxy := (Bound.mul (d := 1) (hx 2) (hy 2) hm).abs_posterior_le hm
  have h₁ := (hx 1).abs_posterior_le hm
  have h₂ := (hy 1).abs_posterior_le hm
  have hm' := mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)
  rw [← abs_mul] at hm'
  refine (abs_sub _ _).trans ((add_le_add hxy hm').trans ?_)
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_size y) (by decide : 2 ≤ 3))
    (crossCost_pos hc hB).le
  refine le_trans ?_ he
  unfold crossCost
  exact le_of_eq (by ring)

variable [CompactSpace Ω] [OpensMeasurableSpace Ω]

theorem totalPair_bound (y : I × Fin 2 → ℝ) (j : I) (a b : Label) :
    |(U.ordered ν y).totalPair j a b| ≤ orderedCost c B * Grid.dimension I * size y ^ 3 := by
  let R := size y ^ 3
  have h₀ : 0 ≤ R := pow_nonneg (size_pos y).le _
  have hv := (U.rate_bound hc hB hS hd hu y j a b 1).abs_posterior_le
    (fun u => (hS u).measurable)
  have hz : size y ^ 1 ≤ R := pow_le_pow_right₀ (one_le_size y) (by decide : 1 ≤ 3)
  have h₁ := hv.trans (mul_le_mul_of_nonneg_left hz (rateCost_pos hc hB _).le)
  have h₂ (i : I) :=
    mixed_bound (V := h.driven) hc hB hS hd y 2 ![i,j] ![a,b]
  rw [U.totalPair_eq]
  refine (abs_add_le _ _).trans ((add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => h₂ i)) h₁).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hm := mixedCost_pos hc hB
  have ht := rateCost_pos hc hB 1
  have hu' := crossCost_pos hc hB
  have hr := size_pos y
  have hg := Grid.one_le_dimension I
  have hc' := Grid.card_le_dimension I
  have h₃ := mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ mixedCost c B * size y ^ 3)
  have h₄ := le_mul_of_one_le_left (by positivity : 0 ≤ rateCost c B 1 * R) hg
  have h₅ : 0 ≤ Grid.dimension I * (2 * crossCost c B * R) :=
    mul_nonneg (zero_le_one.trans hg) (by positivity)
  unfold orderedCost
  dsimp only [R] at *
  linear_combination h₃ + h₄ + h₅

theorem totalTriple_bound (y : I × Fin 2 → ℝ) (j k : I) (a b d : Label) :
    |(U.ordered ν y).totalTriple j k a b d| ≤
      orderedCost c B * Grid.dimension I * size y ^ 3 := by
  have h₁ := U.rateCross_bound hc hB hS hd hu y j k a b d
  have h₂ := U.rateCross_bound hc hB hS hd hu y k j a d b
  have hx (i : I) := mixed_bound (V := h.driven) hc hB hS hd y 3 ![i,j,k] ![a,b,d]
  rw [U.totalTriple_eq]
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => hx i)) h₁)) h₂).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hm := mixedCost_pos hc hB
  have ht := rateCost_pos hc hB 1
  have hu' := crossCost_pos hc hB
  have hr := size_pos y
  have hg := Grid.one_le_dimension I
  have hc' := Grid.card_le_dimension I
  have h₃ := mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ mixedCost c B * size y ^ 3)
  have h₄ := le_mul_of_one_le_left (by positivity : 0 ≤ 2 * crossCost c B * size y ^ 3) hg
  have h₅ : 0 ≤ Grid.dimension I * (rateCost c B 1 * size y ^ 3) :=
    mul_nonneg (zero_le_one.trans hg) (by positivity)
  unfold orderedCost
  linear_combination h₃ + h₄ + h₅

end Acceleration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain.Variation
end
