module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.BoxOperator

/-! The fixed-block version of the operator bounds in continuity/quenched.md,
lines 65–75. Translate both ends of a character difference into a common
positive cube, as in ErgodicBox. Only the norm bound depends on this cube.
The trace per site depends on the two cardinalities. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open Filter StatMech.FrontierA
open Periodic (cube blockGreen)
open scoped InnerProductSpace Pointwise

private theorem fixed_character_le {b k : ℕ} {S : Finset Site} (hS : S ⊆ box b)
    (χ : Periodic.Frequency k) :
    ∀ x ∈ S.image (dyadicProjection k), ‖χ x - 1‖ ≤
      6 * (isingDyadicSide b : ℝ) * Real.sqrt (isingTorusCharacterDispersion χ) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  let q : Site := fun _ => b
  have hL : 2 * b < isingDyadicSide b := by
    rw [isingDyadicSide_eq, pow_succ]
    have h := Nat.lt_two_pow_self (n := b+1)
    omega
  have hq : q ∈ cube b := by
    apply Fintype.mem_piFinset.mpr
    intro i
    apply Finset.mem_Ico.mpr
    dsimp only [q]
    omega
  have hxq : x + q ∈ cube b := by
    apply Fintype.mem_piFinset.mpr
    intro i
    have hi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (hS hx) i)
    apply Finset.mem_Ico.mpr
    simp only [Pi.add_apply, q]
    omega
  have he : ‖χ (dyadicProjection k x) - 1‖ =
      ‖χ (dyadicProjection k (x + q)) - χ (dyadicProjection k q)‖ := by
    rw [map_add, AddChar.map_add_eq_mul, ← mul_one ‖χ (dyadicProjection k x) - 1‖,
      ← AddChar.norm_apply χ (dyadicProjection k q), ← norm_mul, sub_mul, one_mul]
  rw [he, ← sub_sub_sub_cancel_right _ _ (1 : ℂ)]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_character_sub_one_le hxq χ)
    (norm_character_sub_one_le hq χ)).trans_eq ?_)
  ring

theorem exists_fixed_operator_bound :
    ∃ G : ℝ, 0 < G ∧ ∀ {a r : ℕ} {A R : Finset Site},
      A.card = isingDyadicSide a ^ 3 → R.card = isingDyadicSide r ^ 3 →
      ∀ {C : ℝ}, 0 ≤ C → ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ k in atTop,
      ∃ B : EuclideanSpace ℝ (DyadicTorus k) →ₗ[ℝ] EuclideanSpace ℝ (DyadicTorus k),
        B.IsSymmetric ∧ (∀ y, 0 ≤ ⟪y,B y⟫_ℝ) ∧
        (∀ y, ⟪y,B y⟫_ℝ ≤ L * ‖y‖^2) ∧
        (∀ v : DyadicTorus k → ℝ, ⟪WithLp.toLp 2 v,B (WithLp.toLp 2 v)⟫_ℝ =
          C * Infrared.frequencyCost (blockDifference (A.image (dyadicProjection k))
            (R.image (dyadicProjection k)) v)) ∧
        LinearMap.trace ℝ (EuclideanSpace ℝ (DyadicTorus k)) B ≤
          (Fintype.card (DyadicTorus k) : ℝ) * (C * G *
            ((isingDyadicSide a : ℝ)⁻¹ + (isingDyadicSide r : ℝ)⁻¹)) := by
  obtain ⟨G,hG,hgreen⟩ := Periodic.exists_blockGreen_bound
  refine ⟨2 * G, by positivity, ?_⟩
  intro a r A R hA hR C hC
  obtain ⟨b,hb⟩ := (eventually_subset_box (A ∪ R)).exists
  have ha : A.Nonempty := Finset.card_pos.mp (hA.symm ▸ pow_pos (isingDyadicSide_pos a) 3)
  have hr : R.Nonempty := Finset.card_pos.mp (hR.symm ▸ pow_pos (isingDyadicSide_pos r) 3)
  refine ⟨C * (2 * (6 * (isingDyadicSide b : ℝ)))^2, by positivity, ?_⟩
  filter_upwards [eventually_injOn_dyadic A, eventually_injOn_dyadic R, eventually_ge_atTop a,
    eventually_ge_atTop r] with k hAk hRk hak hrk
  let P := A.image (dyadicProjection k)
  let Q := R.image (dyadicProjection k)
  obtain ⟨B,hB,hq,ht⟩ := exists_cost_operator (blockDifference P Q) C
  have hform (y : EuclideanSpace ℝ (DyadicTorus k)) :
      ⟪y,B y⟫_ℝ = C * Infrared.frequencyCost (blockDifference P Q y.ofLp) := hq y.ofLp
  refine ⟨B, hB, ?_, ?_, hq, ?_⟩
  · intro y
    rw [hform]
    exact mul_nonneg hC (Infrared.frequencyCost_nonneg _)
  · intro y
    rw [hform, EuclideanSpace.real_norm_sq_eq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    exact frequencyCost_blockDifference_le (ha.image _) (hr.image _)
      (fixed_character_le (Finset.subset_union_left.trans hb))
      (fixed_character_le (Finset.subset_union_right.trans hb)) y.ofLp
  · have hP : blockGreen (-P) ≤ G / isingDyadicSide a :=
      hgreen a k hak (-P) (by rw [Finset.card_neg, Finset.card_image_of_injOn hAk, hA])
    have hQ : blockGreen (-Q) ≤ G / isingDyadicSide r :=
      hgreen r k hrk (-Q) (by rw [Finset.card_neg, Finset.card_image_of_injOn hRk, hR])
    have hd (i : DyadicTorus k) :
        C * Infrared.frequencyCost (blockDifference P Q (Pi.single i 1)) ≤
          C * (2 * G) * ((isingDyadicSide a : ℝ)⁻¹ + (isingDyadicSide r : ℝ)⁻¹) := by
      have hu := (frequencyCost_blockDifference_single_le P Q i).trans
        (mul_le_mul_of_nonneg_left (add_le_add hP hQ) (by norm_num))
      refine (mul_le_mul_of_nonneg_left hu hC).trans_eq ?_
      simp only [div_eq_mul_inv]
      ring
    rw [ht]
    exact (Finset.sum_le_sum (fun i _ => hd i)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
end
