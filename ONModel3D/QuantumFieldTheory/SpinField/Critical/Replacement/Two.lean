module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Projection

/-! Restoring two orthogonal signs. The u-sign probabilities do not
see the v-sign. Restoring u while folding v therefore recovers the
one-axis folded law, to which the one-axis theorem applies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Sign
open scoped Topology InnerProductSpace NNReal

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
  {Λ Ω S : Finset Site} {u : Spin N} {σ τ : SpinConfiguration N}
  {v : Spin N}

theorem height_other_mirror (huv : ⟪u.val,v.val⟫_ℝ = 0) (s : Spin N) :
    height u (rotateSpin (Sign.mirror v) s) = height u s := by
  change ⟪u.val,Sign.mirror v s.val⟫_ℝ = ⟪u.val,s.val⟫_ℝ
  rw [mirror_apply,inner_sub_right,real_inner_smul_right,huv,mul_zero,sub_zero]

theorem height_other_upper (huv : ⟪u.val,v.val⟫_ℝ = 0) (s : Spin N) :
    height u (upper v s) = height u s := by
  unfold upper Sign.flip
  split
  · rfl
  · exact height_other_mirror huv s

theorem upper_comm (huv : ⟪u.val,v.val⟫_ℝ = 0) (s : Spin N) :
    upper u (upper v s) = upper v (upper u s) := by
  have hvu := (real_inner_comm u.val v.val).trans huv
  apply Subtype.ext
  simp only [upper_val,foot,height_other_upper huv,height_other_upper hvu]
  abel

theorem upper_flip (huv : ⟪u.val,v.val⟫_ℝ = 0) (b : Bool) (s : Spin N) :
    upper v (Sign.flip u b s) = Sign.flip u b (upper v s) := by
  cases b with
  | true => rfl
  | false =>
    have hvu := (real_inner_comm u.val v.val).trans huv
    apply Subtype.ext
    change (upper v (rotateSpin (Sign.mirror u) s)).val = Sign.mirror u (upper v s).val
    rw [upper_val,foot,height_other_mirror hvu,mirror_apply,height_other_upper huv,upper_val,foot]
    change Sign.mirror u s.val - _ + _ = _
    rw [mirror_apply]
    abel

theorem positive_comm (huv : ⟪u.val,v.val⟫_ℝ = 0) (σ : SpinConfiguration N) :
    positive u (positive v σ) = positive v (positive u σ) :=
  funext fun x => upper_comm huv (σ x)

theorem positive_other_assign (huv : ⟪u.val,v.val⟫_ℝ = 0) (σ : SpinConfiguration N)
    (b : Assignment Λ) :
    positive v (assign u σ b) = assign u (positive v σ) b := by
  funext x
  by_cases hx : x ∈ Λ
  · rw [assign_in _ (positive _ _) _ hx]
    change upper v (assign u σ b x) = _
    rw [assign_in _ _ _ hx,upper_flip huv,← upper_comm huv]
    rfl
  · rw [assign_out _ (positive _ _) _ hx]
    exact congrArg (upper v) (assign_out _ _ _ hx)

theorem update_other_positive (huv : ⟪u.val,v.val⟫_ℝ = 0) (β : ℝ) (Λ : Finset Site)
    (F : SpinConfiguration N → ℝ) (σ : SpinConfiguration N) :
    update u β Λ (F ∘ positive v) σ = update u β Λ F (positive v σ) := by
  unfold update
  apply Finset.sum_congr rfl
  intro b _
  rw [Function.comp_apply,positive_other_assign huv]
  exact congrArg (F _ * ·) (chance_eq (τ := positive v σ)
    (fun x => (height_other_upper huv (σ x)).symm) β b)

theorem limit_other_positive (huv : ⟪u.val,v.val⟫_ℝ = 0) (hβ : 0 ≤ β)
    {F : SpinConfiguration N → ℝ} (hf : Continuous F) (σ : SpinConfiguration N) :
    (∫ τ, F (positive v τ) ∂(limitLaw u β σ).toMeasure) =
      ∫ τ, F τ ∂(limitLaw u β (positive u (positive v σ))).toMeasure := by
  rw [limitLaw_positive]
  refine tendsto_nhds_unique_of_eventuallyEq
    (tendsto_plus u hβ σ (hf.comp (continuous_positive v)))
    (tendsto_plus u hβ (positive v σ) hf) ?_
  filter_upwards with Λ
  rw [plus,plus,positive_comm huv σ]
  exact update_other_positive huv β Λ F (positive u σ)

theorem Controlled.folded (hν : Controlled β ν) (hβ : 0 ≤ β)
    (hm : spontaneousMagnetization N β = 0) (huv : ⟪u.val,v.val⟫_ℝ = 0)
    {F : SpinConfiguration N → ℝ} (hf : Continuous F) :
    (∫ τ, F τ ∂(ν.map (positive v)).toMeasure) =
      ∫ σ, ∫ τ, F τ ∂(limitLaw u β σ).toMeasure ∂(ν.map (positive u ∘ positive v)).toMeasure := by
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [integral_map (continuous_positive v).aemeasurable hf.aestronglyMeasurable,
    hν.integral hβ hm u (F := fun τ => F (positive v τ)) (hf.comp (continuous_positive v)),
    integral_map ((continuous_positive u).comp (continuous_positive v)).aemeasurable
      (measurable_reading u hβ hf).aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall (limit_other_positive huv hβ hf))

theorem equal_of_two (hβ : 0 < β) (hm : spontaneousMagnetization N β = 0)
    (hμ : Controlled β μ) (hν : Controlled β ν) (huv : ⟪u.val,v.val⟫_ℝ = 0)
    (he : μ.map (positive u ∘ positive v) = ν.map (positive u ∘ positive v)) :
    μ = ν := by
  apply equal_of_positive (u := v) hβ hm hμ hν
  apply ext_of_observe
  intro S F
  rw [hμ.folded hβ.le hm huv (observe F).continuous,hν.folded hβ.le hm huv (observe F).continuous,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement
end
