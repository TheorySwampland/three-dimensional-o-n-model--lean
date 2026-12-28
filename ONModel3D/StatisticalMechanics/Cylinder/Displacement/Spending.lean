module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Range

/-! The second moment of the divergence is bounded by the local mass of marked endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement

open MeasureTheory Filter
open Stiffness
open Stiffness.Mark
open FixedCenter.Large.Wick (signed energy)
open LeeYang (mean prior partition)
open scoped InnerProductSpace

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+}
variable {J : V → V → ℝ} {H : V → SpinSpace N} {f ℓ q a : V → ℝ}
variable {u v : SpinSpace N} {E : Axes N}
variable {F G : (V → Spin N) → ℝ} {A B : Finset V} {C D : ℝ}

open LayerBridge.Capacity (mean_add mean_sub mean_const_mul mean_mono mean_const
  mean_le abs_mean_le)

open FixedCenter.Large.Window (mean_sum)

theorem expense_eq (J : V → V → ℝ) (H : V → SpinSpace N) (E : Axes N)
    (f : V → ℝ) (D : ℝ) (i : V) :
    mean (spinAction J H) (expense J H E f D i) =
      f i + (∑ j, J i j * mean (spinAction J H) (endpoint J H E.p f j)) +
        D * mean (spinAction J H) (endpoint J H E.p f i) := by
  have hc := continuous_endpoint J H E.p f
  have ht (j : V) : Continuous fun σ => J i j * endpoint J H E.p f j σ :=
    continuous_const.mul (hc j)
  unfold expense rise
  rw [mean_add _ (continuous_const.fun_add (continuous_finsetSum _ fun j _ => ht j))
      (continuous_const.fun_mul (hc i)) continuous_spinAction,
    mean_add _ continuous_const (continuous_finsetSum _ fun j _ => ht j) continuous_spinAction,
    mean_sum continuous_spinAction _ _ ht,mean_const continuous_spinAction]
  simp only [mean_const_mul]

theorem expense_le (h : Control J H D) (i : V) (hi : f i = 0) (hC : 0 ≤ C)
    (hu : ∀ j ∈ starSet J i, mean (spinAction J H) (endpoint J H E.p f j) ≤ C) :
    mean (spinAction J H) (expense J H E f D i) ≤ 2*D*C := by
  rw [expense_eq,hi,zero_add,two_mul,add_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (hu i (mem_star.mpr (.inl rfl))) h.positive.le)
  have he := (le_add_of_nonneg_right (norm_nonneg _)).trans (h.row i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he hC)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj : J i j = 0
  · rw [hj,zero_mul,zero_mul]
  · exact mul_le_mul_of_nonneg_left (hu j (mem_star.mpr (.inr hj))) (h.nonneg i j)

theorem score_sq (h : Control J H D) (hf : Label H E f) (i : V) (hi : f i = 0)
    (hC : 0 ≤ C)
    (hu : ∀ j ∈ starSet J i, mean (spinAction J H) (endpoint J H E.p f j) ≤ C) :
    mean (spinAction J H) (fun σ => score J H E f i σ ^2) ≤ (2*D)^2*C := by
  have hd := h.positive
  rw [pow_two, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (expense_le h i hi hC hu) (by positivity))
  rw [← mean_const_mul]
  refine mean_mono continuous_spinAction ((continuous_score _ _ _ _ _).fun_pow _)
    (continuous_const.fun_mul (continuous_expense _ _ _ _ _ _)) fun σ => ?_
  obtain ⟨he,hc⟩ := score_le h hf i σ
  rw [← sq_abs,pow_two]
  exact mul_le_mul (he.trans hc) he (abs_nonneg _) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement
end
