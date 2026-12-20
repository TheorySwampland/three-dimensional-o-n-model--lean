module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Projection
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Character
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.BlockTrace
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.BlockNorm
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.CostOperator

/-! The covariance operator for the difference of cube averages in
continuity/quenched.md, lines 60–76. The larger cube controls the norm,
while the smaller cube controls the trace per site. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open StatMech.FrontierA
open Periodic (cube blockGreen)
open scoped InnerProductSpace Pointwise

private theorem image_character_le {a r k : ℕ} (har : a ≤ r) (χ : Periodic.Frequency k) :
    ∀ x ∈ (cube a).image (dyadicProjection k), ‖χ x - 1‖ ≤
      3 * (isingDyadicSide r : ℝ) * Real.sqrt (isingTorusCharacterDispersion χ) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  exact norm_character_sub_one_le (cube_subset_cube har hy) χ

theorem frequencyCost_box_le {a r k : ℕ} (har : a ≤ r) (v : DyadicTorus k → ℝ) :
    Infrared.frequencyCost (blockDifference ((cube a).image (dyadicProjection k))
      ((cube r).image (dyadicProjection k)) v) ≤
      (6 * (isingDyadicSide r : ℝ))^2 * ∑ x, (v x)^2 := by
  have h := frequencyCost_blockDifference_le (image_cube_nonempty a k)
    (image_cube_nonempty r k) (image_character_le har) (image_character_le le_rfl) v
  rwa [← mul_assoc, show (2 : ℝ) * 3 = 6 by norm_num] at h

theorem exists_box_operator_bound :
    ∃ G : ℝ, 0 < G ∧ ∀ {a r k : ℕ}, a ≤ r → r ≤ k → ∀ {C : ℝ}, 0 ≤ C →
      ∃ B : EuclideanSpace ℝ (DyadicTorus k) →ₗ[ℝ] EuclideanSpace ℝ (DyadicTorus k),
        B.IsSymmetric ∧ (∀ y, 0 ≤ ⟪y,B y⟫_ℝ) ∧
        (∀ y, ⟪y,B y⟫_ℝ ≤ C * (6 * (isingDyadicSide r : ℝ))^2 * ‖y‖^2) ∧
        (∀ v : DyadicTorus k → ℝ, ⟪WithLp.toLp 2 v,B (WithLp.toLp 2 v)⟫_ℝ =
          C * Infrared.frequencyCost (blockDifference ((cube a).image (dyadicProjection k))
            ((cube r).image (dyadicProjection k)) v)) ∧
        LinearMap.trace ℝ (EuclideanSpace ℝ (DyadicTorus k)) B ≤
          (Fintype.card (DyadicTorus k) : ℝ) * (C * G / isingDyadicSide a) := by
  obtain ⟨G,hG,hgreen⟩ := Periodic.exists_blockGreen_bound
  refine ⟨4 * G, by positivity, ?_⟩
  intro a r k har hrk C hC
  let A := (cube a).image (dyadicProjection k)
  let R := (cube r).image (dyadicProjection k)
  obtain ⟨B,hB,hq,ht⟩ := exists_cost_operator (blockDifference A R) C
  have hform (y : EuclideanSpace ℝ (DyadicTorus k)) :
      ⟪y,B y⟫_ℝ = C * Infrared.frequencyCost (blockDifference A R y.ofLp) := hq y.ofLp
  refine ⟨B, hB, ?_, ?_, hq, ?_⟩
  · intro y
    rw [hform]
    exact mul_nonneg hC (Infrared.frequencyCost_nonneg _)
  · intro y
    rw [hform, EuclideanSpace.real_norm_sq_eq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (frequencyCost_box_le har y.ofLp) hC
  · have hg (s : ℕ) (has : a ≤ s) (hsk : s ≤ k) :
        blockGreen (-((cube s).image (dyadicProjection k))) ≤ G / isingDyadicSide a := by
      have hs : isingDyadicSide a ≤ isingDyadicSide s := by
        rw [isingDyadicSide_eq, isingDyadicSide_eq]
        exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right has 2)
      refine (hgreen s k hsk (-((cube s).image (dyadicProjection k))) ?_).trans
        (div_le_div_of_nonneg_left hG.le (Nat.cast_pos.mpr (isingDyadicSide_pos a))
          (Nat.cast_le.mpr hs))
      rw [Finset.card_neg, image_cube_card hsk]
    have hd (i : DyadicTorus k) :
        C * Infrared.frequencyCost (blockDifference A R (Pi.single i 1)) ≤
          C * (4 * G) / isingDyadicSide a := by
      rw [mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ hC
      refine (frequencyCost_blockDifference_single_le A R i).trans ?_
      refine (mul_le_mul_of_nonneg_left
        (add_le_add (hg a le_rfl (har.trans hrk)) (hg r har hrk)) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
      ring
    rw [ht]
    exact (Finset.sum_le_sum (fun i _ => hd i)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
end
