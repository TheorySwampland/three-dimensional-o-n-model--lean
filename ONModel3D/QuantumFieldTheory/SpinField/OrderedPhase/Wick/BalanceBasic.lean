module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.TileDerivative

/-! Local bilinear forms with one differentiated and one ordinary
test. After localizing the ordinary slot, a common constant multiplier
cancels in the difference of the two placements of a test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick

open QFTInfra.Foundation
open Critical (RealTest)

structure LocalForm (T : RealTest →ₗ[ℝ] RealTest →ₗ[ℝ] ℝ) (U : Set (Point 2)) : Prop where
  separated : ∀ f g : RealTest, HasCompactSupport (⇑f) → HasCompactSupport (⇑g) →
    tsupport (⇑f) ⊆ U → tsupport (⇑g) ⊆ U →
    Disjoint (tsupport (⇑f)) (tsupport (⇑g)) → T f g = 0
  bound : ∃ D : ℝ, 0 < D ∧ ∀ (x : Point 2) (r M L : ℝ),
    0 < r → 0 ≤ M → 0 ≤ L → ∀ f g : RealTest,
      (∀ y, ‖negativeLaplace f y‖ ≤ M) → (∀ y, ‖g y‖ ≤ L) →
      (∀ y, r < ‖y-x‖ → f y = 0) → (∀ y, r < ‖y-x‖ → g y = 0) →
      |T f g| ≤ D * r^5 * M * L

variable {T : RealTest →ₗ[ℝ] RealTest →ₗ[ℝ] ℝ} {U : Set (Point 2)}

theorem LocalForm.cut_right (h : LocalForm T U) (u χ f g : RealTest)
    (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g))
    (hfu : tsupport (⇑f) ⊆ U) (hgu : tsupport (⇑g) ⊆ U)
    (hsub : tsupport (⇑(g - testMul χ g)) ⊆ tsupport (⇑g))
    (hd : Disjoint (tsupport (⇑u)) (tsupport (⇑(g - testMul χ g)))) :
    T (testMul u f) g = T (testMul u f) (testMul χ g) := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact h.separated _ _ (hasCompactSupport_testMul_right _ hf)
    (hg.isCompact.of_isClosed_subset (isClosed_tsupport _) hsub)
    ((tsupport_testMul_right _ _).trans hfu) (hsub.trans hgu)
    (hd.mono_left (tsupport_testMul_left _ _))

private theorem testMul_sub_smul (u v f : RealTest) (a : ℝ) :
    testMul u (testMul v f - a • f) = testMul u (testMul v f) - a • testMul u f := by
  ext y
  simp only [testMul_apply, sub_apply, smul_apply, smul_eq_mul]
  ring

theorem LocalForm.center_difference (h : LocalForm T U) (u χ v f g : RealTest) (a : ℝ)
    (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g))
    (hfu : tsupport (⇑f) ⊆ U) (hgu : tsupport (⇑g) ⊆ U)
    (hsub : ∀ p : RealTest, tsupport (⇑(p - testMul χ p)) ⊆ tsupport (⇑p))
    (hd : ∀ p : RealTest, Disjoint (tsupport (⇑u)) (tsupport (⇑(p - testMul χ p)))) :
    T (testMul u (testMul v f)) g - T (testMul u f) (testMul v g) =
      T (testMul u (testMul v f - a • f)) (testMul χ g) -
      T (testMul u f) (testMul χ (testMul v g - a • g)) := by
  rw [h.cut_right u χ _ g (hasCompactSupport_testMul_right v hf) hg
    ((tsupport_testMul_right _ _).trans hfu) hgu (hsub g) (hd g),
    h.cut_right u χ f _ hf (hasCompactSupport_testMul_right v hg)
      hfu ((tsupport_testMul_right _ _).trans hgu) (hsub _) (hd _)]
  simp only [testMul_sub_smul, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul]
  ring

/-- A cutoff bounded by one and supported on a ball of radius r
multiplies the centered ordinary test with a gain of r. -/
theorem exists_cutoff_sub_bound (v g : RealTest) :
    ∃ L : ℝ, 0 < L ∧ ∀ (x : Point 2) (r : ℝ), 0 < r → ∀ χ : RealTest,
      (∀ y, χ y ∈ Set.Icc (0 : ℝ) 1) → (∀ y, r < ‖y-x‖ → χ y = 0) →
      ∀ y : Point 2, ‖testMul χ g y‖ ≤ L ∧ ‖testMul χ (testMul v g - v x • g) y‖ ≤ L * r := by
  obtain ⟨V, hV, Hv⟩ := exists_test_lipschitz_bound v
  obtain ⟨G, hG, Hg⟩ := exists_test_derivative_bound g
  refine ⟨G + V * G, by positivity, fun x r hr χ hχ ho y => ?_⟩
  have h1 : ‖χ y‖ ≤ 1 := by rw [Real.norm_of_nonneg (hχ y).1]; exact (hχ y).2
  have hm (a : RealTest) : ‖testMul χ a y‖ ≤ ‖a y‖ := by
    rw [testMul_apply, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  refine ⟨(hm g).trans ((Hg 0 y).1.trans (le_add_of_nonneg_right (by positivity))), ?_⟩
  by_cases hy : r < ‖y-x‖
  · rw [testMul_apply, ho y hy, zero_mul, norm_zero]
    positivity
  refine (hm _).trans ?_
  simp only [testMul_apply, sub_apply, smul_apply, smul_eq_mul, ← sub_mul, norm_mul]
  calc
    _ ≤ V * r * G := mul_le_mul ((Hv y x).trans (mul_le_mul_of_nonneg_left
      (le_of_not_gt hy) hV.le)) (Hg 0 y).1 (norm_nonneg _) (by positivity)
    _ = V * G * r := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hG.le) hr.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick
end
