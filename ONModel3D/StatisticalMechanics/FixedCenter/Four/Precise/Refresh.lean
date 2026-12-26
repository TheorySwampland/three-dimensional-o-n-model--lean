module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise.Mean

/-! Replacing one spin by an independent uniform draw. A bounded change in action is
the only price when estimating a nonnegative reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise

open MeasureTheory LeeYang Moderate Moderate.Record Function
open Moderate.Variance (Tame)

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ+}
  {H F : (I → Spin N) → ℝ} (i : I)

theorem refresh_preserving :
    MeasurePreserving (fun p : (I → Spin N) × Spin N => update p.1 i p.2)
      ((prior I N).prod (sphereLaw N)) (prior I N) := by
  let f (p : (I → Spin N) × Spin N) := update p.1 i p.2
  have hf : Continuous f := continuous_fst.update _ continuous_snd
  have h := (MeasurePreserving.id (prior I N)).prod
    (measurePreserving_eval (fun _ : I => sphereLaw N) i)
  have he : f ∘ Prod.map id (eval i) =
      fun p : (I → Spin N) × (I → Spin N) => mix (Finset.univ.erase i) p.1 p.2 := by
    funext p j
    by_cases hj : j = i
    · subst j
      simp [f, mix]
    · simp [f, mix, hj]
  refine ⟨hf.measurable, ?_⟩
  rw [← h.map_eq, Measure.map_map hf.measurable h.measurable, he]
  exact (mix_preserving _).map_eq

theorem tame_update (hF : Tame F) (u : Spin N) : Tame fun σ => F (update σ i u) := by
  have h : Continuous fun σ : I → Spin N => update σ i u :=
    continuous_id.update i continuous_const
  obtain ⟨M,hM⟩ := hF.2
  exact ⟨hF.1.comp h.measurable, M, fun _ => hM _⟩

theorem refresh_integrable (hH : Continuous H) (hF : Tame F) :
    Integrable (fun u => mean H fun σ => F (update σ i u)) (sphereLaw N) := by
  have := law_probability hH
  have hc : Continuous fun p : (I → Spin N) × Spin N => update p.1 i p.2 :=
    continuous_fst.update i continuous_snd
  obtain ⟨M,hM⟩ := hF.2
  have hi : Integrable (fun p : (I → Spin N) × Spin N => F (update p.1 i p.2))
      ((law H).prod (sphereLaw N)) :=
    Integrable.of_bound (hF.1.comp hc.measurable).aestronglyMeasurable M
      (ae_of_all _ fun _ => hM _)
  simp only [mean_eq_integral]
  exact hi.integral_prod_right

theorem refresh_le (hH : Continuous H) (hF : Tame F) (h₀ : ∀ σ, 0 ≤ F σ)
    {c : ℝ} (hc : ∀ σ u, Real.exp (H (update σ i u)) ≤ c * Real.exp (H σ)) :
    mean H F ≤ c * ∫ u, mean H (fun σ => F (update σ i u)) ∂sphereLaw N := by
  let μ := (prior I N).prod (sphereLaw N)
  let f (p : (I → Spin N) × Spin N) := update p.1 i p.2
  let G (σ : I → Spin N) := F σ * Real.exp (H σ)
  let K (p : (I → Spin N) × Spin N) := F (f p) * Real.exp (H p.1)
  have hf := refresh_preserving (N := N) i
  have hK : Integrable K μ := by
    obtain ⟨M,hM⟩ := hF.2
    obtain ⟨B,hB⟩ := exists_bound hH.rexp
    refine Integrable.of_bound
      (((hF.1.comp hf.measurable).mul (hH.rexp.measurable.comp measurable_fst)).aestronglyMeasurable)
      (M * B) (ae_of_all _ fun p => ?_)
    change |F (f p) * Real.exp (H p.1)| ≤ _
    rw [abs_mul]
    exact mul_le_mul (hM _) (hB _) (abs_nonneg _) ((abs_nonneg _).trans (hM (f p)))
  have he : ∫ σ, G σ ∂prior I N = ∫ p, G (f p) ∂μ := by
    have hm : Measurable G := hF.1.mul hH.rexp.measurable
    have hh := integral_map (μ := (prior I N).prod (sphereLaw N)) hf.measurable.aemeasurable (f := G) hm.aestronglyMeasurable
    rw [hf.map_eq] at hh
    exact hh
  have h₁ : ∫ p, G (f p) ∂μ ≤ ∫ p, c * K p ∂μ := by
    refine integral_mono_of_nonneg
      (ae_of_all μ fun p => mul_nonneg (h₀ _) (Real.exp_pos _).le) (hK.const_mul _) ?_
    refine ae_of_all μ fun p => ?_
    change F (f p) * Real.exp (H (f p)) ≤ c * (F (f p) * Real.exp (H p.1))
    rw [mul_left_comm c]
    exact mul_le_mul_of_nonneg_left (hc _ _) (h₀ _)
  unfold mean
  rw [integral_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (LeeYang.partition_pos hH).le
  rw [integral_const_mul, integral_prod_symm _ hK] at h₁
  exact he.trans_le h₁

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise
end
