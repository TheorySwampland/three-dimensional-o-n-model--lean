module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Order

/-! The positive and negative frozen-sign boundary conditions bound every
intermediate update. A Lipschitz test is squeezed by the total expected
height over its finite set of observation sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Sign
open scoped Topology InnerProductSpace NNReal

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
  {Λ Ω S : Finset Site} {u : Spin N} {σ τ : SpinConfiguration N}

private theorem signs_mirror (u : Spin N) (σ : SpinConfiguration N) (b : Assignment Λ) :
    signs u (fun i => rotateConfig (Sign.mirror u) σ i.val) (fun i => !(b i)) =
      rotatePattern (Sign.mirror u) Λ (signs u (fun i => σ i.val) b) := by
  rw [signs_not]
  apply congrArg (rotatePattern _ _)
  funext i
  exact congrArg (Sign.flip u (b i)) (congrFun (positive_mirror u σ) i.val)

theorem assign_mirror (u : Spin N) (σ : SpinConfiguration N) (b : Assignment Λ) :
    assign u (rotateConfig (Sign.mirror u) σ) (fun i => !(b i)) =
      rotateConfig (Sign.mirror u) (assign u σ b) := by
  rw [assign,signs_mirror,rotate_fill]
  rfl

theorem factor_mirror (u : Spin N) (β : ℝ) (σ : SpinConfiguration N) (b : Assignment Λ) :
    factor u β (rotateConfig (Sign.mirror u) σ) (fun i => !(b i)) = factor u β σ b := by
  rw [factor,W,signs_mirror]
  exact rotate_weight (Sign.mirror u) β Λ (fun x => (σ x).val) _

theorem update_mirror (u : Spin N) (β : ℝ) (Λ : Finset Site) (F : SpinConfiguration N → ℝ)
    (σ : SpinConfiguration N) :
    update u β Λ F (rotateConfig (Sign.mirror u) σ) =
      update u β Λ (F ∘ rotateConfig (Sign.mirror u)) σ := by
  let f := fun b : Assignment Λ => fun i => !(b i)
  have hi : Function.Involutive f := fun b => funext fun i => Bool.not_not (b i)
  have he (G : Assignment Λ → ℝ) : ∑ b, G b = ∑ b : Assignment Λ, G (fun i => !(b i)) :=
    (Equiv.sum_comp hi.toPerm G).symm
  rw [update_quotient,update_quotient,mass,mass,he,he (factor u β (rotateConfig (Sign.mirror u) σ))]
  simp only [assign_mirror,factor_mirror,Function.comp_apply]

theorem upward_height (u : Spin N) (S : Finset Site) : Upward u (observe (heightSum u S)) :=
  fun _ _ _ he => Finset.sum_le_sum fun i _ => he i.val

theorem abs_height_le (u : Spin N) (hβ : 0 ≤ β) (Λ S : Finset Site)
    (σ : SpinConfiguration N) :
    |update u β Λ (observe (heightSum u S)) σ| ≤ plus u β Λ (observe (heightSum u S)) σ := by
  have hc := (upward_height u S).le_plus hβ Λ (rotateConfig (Sign.mirror u) σ)
  have he : (observe (heightSum u S)) ∘ rotateConfig (Sign.mirror u) =
      fun τ => -observe (heightSum u S) τ := by
    funext τ
    change (∑ i : ↥S, height u (rotateSpin (Sign.mirror u) (τ i.val))) =
      -∑ i : ↥S, height u (τ i.val)
    simp only [height_mirror,Finset.sum_neg_distrib]
  rw [update_mirror,he,update_neg,plus,positive_mirror] at hc
  exact abs_le.mpr ⟨neg_le.mp hc,(upward_height u S).le_plus hβ Λ σ⟩

theorem plus_height_nonneg (u : Spin N) (hβ : 0 ≤ β) (Λ S : Finset Site)
    (σ : SpinConfiguration N) : 0 ≤ plus u β Λ (observe (heightSum u S)) σ :=
  (abs_nonneg _).trans (abs_height_le u hβ Λ S σ)

theorem update_adjusted_le (u : Spin N) (hβ : 0 ≤ β) (Λ : Finset Site)
    {F : C(Pattern N S,ℝ)} {L : ℝ≥0} (hf : LipschitzWith L F) (σ : SpinConfiguration N) :
    update u β Λ (observe F) σ - plus u β Λ (observe F) σ ≤
      2 * L * plus u β Λ (observe (heightSum u S)) σ := by
  have h := (upward_observe (increasing_adjusted u hf)).le_plus hβ Λ σ
  have ht := mul_le_mul_of_nonneg_left (abs_le.mp (abs_height_le u hβ Λ S σ)).1 L.coe_nonneg
  have he : ⇑(observe ((L:ℝ) • heightSum u S + F)) =
      fun τ => (L:ℝ) * observe (heightSum u S) τ + observe F τ := rfl
  rw [he,update_affine,plus,update_affine] at h
  unfold plus at ht ⊢
  linarith only [h,ht]

theorem update_bound (u : Spin N) (hβ : 0 ≤ β) (Λ : Finset Site)
    {F : C(Pattern N S,ℝ)} {L : ℝ≥0} (hf : LipschitzWith L F) (σ : SpinConfiguration N) :
    |update u β Λ (observe F) σ - plus u β Λ (observe F) σ| ≤
      2 * L * plus u β Λ (observe (heightSum u S)) σ := by
  refine abs_le.mpr ⟨?_,update_adjusted_le u hβ Λ hf σ⟩
  have h := update_adjusted_le u hβ Λ (F := -F) hf.neg σ
  rw [show ⇑(observe (-F)) = fun τ => -(observe F τ) from rfl,update_neg,plus,update_neg] at h
  change -_ ≤ update u β Λ (observe F) σ - update u β Λ (observe F) (positive u σ)
  linarith only [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement
end
