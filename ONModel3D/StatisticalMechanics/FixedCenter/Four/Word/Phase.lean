module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Law
import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Increase

/-! Removing the complex phases of the test words at fixed radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word

open PhaseDiagram MeasureTheory

variable {V E J : Type} [Fintype V] [Fintype E] [Fintype J]
  (χ : E → XY.Charge V) (ξ : J → XY.Charge V)
  {A : E → ℝ} {b : J → ℝ}

omit [Fintype V] in
theorem score_sum (A : E → ℝ) (b : J → ℝ) (v : J → Circle) :
    score (Sum.elim χ ξ) (Sum.elim A b) (Sum.elim 1 v) = score χ A 1 + score ξ b v := by
  funext θ
  rw [score, Fintype.sum_sum_type]
  rfl

omit [Fintype V] in
theorem score_sum_one (A : E → ℝ) (b : J → ℝ) :
    score (Sum.elim χ ξ) (Sum.elim A b) 1 = score χ A 1 + score ξ b 1 := by
  have h : (Sum.elim (1 : E → Circle) (1 : J → Circle)) = 1 := by
    funext i
    cases i <;> rfl
  rw [← h, score_sum]

theorem law_tilted (A : E → ℝ) (b : J → ℝ) :
    (law χ A).tilted (score ξ b 1) = law (Sum.elim χ ξ) (Sum.elim A b) := by
  rw [law, law, tilted_tilted (integrable_score_exp χ A 1), score_sum_one]

theorem partition_ratio (A : E → ℝ) (b : J → ℝ) (v : J → Circle) :
    (∫ θ, XY.angleWeight ξ b v θ ∂law χ A) =
      XY.partition (Sum.elim χ ξ) (Sum.elim A b) (Sum.elim 1 v) / XY.partition χ A 1 := by
  change (∫ θ, Real.exp (score ξ b v θ) ∂((XY.product V).tilted (score χ A 1))) = _
  rw [integral_exp_tilted, ← score_sum]
  rfl

theorem angle_mean_pos (A : E → ℝ) (b : J → ℝ) (v : J → Circle) :
    0 < ∫ θ, XY.angleWeight ξ b v θ ∂law χ A :=
  integral_exp_pos (integrable_score_exp ξ b v)

theorem phase_le (hA : ∀ e, 0 ≤ A e) (hb : ∀ j, 0 ≤ b j) (v : J → Circle) :
    (∫ θ, XY.angleWeight ξ b v θ ∂law χ A) ≤ (∫ θ, XY.angleWeight ξ b 1 θ ∂law χ A) := by
  rw [partition_ratio, partition_ratio]
  have h : (Sum.elim (1 : E → Circle) (1 : J → Circle)) = 1 := by
    funext i
    cases i <;> rfl
  rw [h]
  exact div_le_div_of_nonneg_right
    (LayerBridge.Twist.partition_le _ (sum_nonneg hA hb) _) (XY.partition_pos _ _ _).le

theorem one_le_angle_mean (hA : ∀ e, 0 ≤ A e) (hb : ∀ j, 0 ≤ b j) :
    1 ≤ ∫ θ, XY.angleWeight ξ b 1 θ ∂law χ A := by
  have hi : Integrable (score ξ b 1) (law χ A) :=
    (continuous_score ξ b 1).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₁ := integral_mono (hi.add (integrable_const 1)) (integrable_score_exp ξ b 1)
    (fun θ => Real.add_one_le_exp (score ξ b 1 θ))
  simp only [Pi.add_apply] at h₁
  rw [integral_add hi (integrable_const _), integral_score] at h₁
  simp only [integral_const, probReal_univ, one_smul] at h₁
  exact le_trans (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ =>
    mul_nonneg (hb j) (XY.fourier_nonneg χ hA (ξ j)))) h₁

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
