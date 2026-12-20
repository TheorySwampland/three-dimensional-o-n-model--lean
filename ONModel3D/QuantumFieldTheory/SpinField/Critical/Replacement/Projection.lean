module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Recovery

/-! The signed-height kernel depends on the chosen environment only
through its heights. A factor independent of all signs cancels in
normalization. A one-axis projection alone determines the recovered law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Sign
open scoped Topology InnerProductSpace NNReal

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
  {Λ Ω S : Finset Site} {u : Spin N} {σ τ : SpinConfiguration N}

theorem height_assign_eq (he : ∀ x, height u (σ x) = height u (τ x))
    (b : Assignment Λ) (x : Site) :
    height u (assign u σ b x) = height u (assign u τ b x) := by
  by_cases hx : x ∈ Λ
  · rw [assign_in _ _ _ hx,assign_in _ τ _ hx]
    cases hb : b ⟨x,hx⟩ <;> simp [Sign.flip,height_mirror,height_abs,he]
  · rw [assign_out _ _ _ hx,assign_out _ τ _ hx,he]

theorem factor_cross (he : ∀ x, height u (σ x) = height u (τ x))
    (β : ℝ) (b c : Assignment Λ) :
    factor u β σ b * factor u β τ c = factor u β τ b * factor u β σ c := by
  simp only [factor_energy,Pressure.energy_apply,← Real.exp_add,← mul_add,← Finset.sum_add_distrib]
  refine congrArg (fun z => Real.exp (β * z)) (Finset.sum_congr rfl ?_)
  intro e _
  simp only [bond_assign,height_assign_eq he]
  ring

theorem chance_eq (he : ∀ x, height u (σ x) = height u (τ x))
    (β : ℝ) (b : Assignment Λ) : chance u β σ b = chance u β τ b := by
  rw [chance,chance,div_eq_div_iff (mass_pos _ _ _ _).ne' (mass_pos _ _ _ _).ne',
    mass,mass,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => factor_cross he β b c

theorem positive_law_of_projection (he : μ.map (projection u) = ν.map (projection u)) :
    μ.map (positive u) = ν.map (positive u) := by
  let f (σ : SpinConfiguration N) (x : Site) := (σ x).val
  have hf : Continuous f := continuous_pi (continuous_spin N)
  have hi : Function.Injective f := fun _ _ h => funext fun x => Subtype.ext (congrFun h x)
  let g (v : Site → SpinSpace N) (x : Site) :=
    v x + Real.sqrt (1 - ‖v x‖^2) • u.val
  have hg : Continuous g := continuous_pi fun x =>
    (continuous_apply x).add ((Real.continuous_sqrt.comp (continuous_const.sub
      ((continuous_apply x).norm.pow 2))).smul continuous_const)
  have hc : f ∘ positive u = g ∘ projection u := by
    funext σ x
    change (upper u (σ x)).val = _
    rw [upper_val,foot_abs]
    rfl
  apply ProbabilityMeasure.toMeasure_injective
  apply (hf.isClosedEmbedding hi).measurableEmbedding.map_injective
  have hm := congrArg ProbabilityMeasure.toMeasure he
  simp only [ProbabilityMeasure.toMeasure_map,Measure.map_map hf.measurable
    (continuous_positive u).measurable,hc,← Measure.map_map hg.measurable
    (continuous_projection u).measurable] at hm ⊢
  rw [hm]

theorem equal_of_projection (hβ : 0 < β) (hm : spontaneousMagnetization N β = 0)
    (hμ : Controlled β μ) (hν : Controlled β ν)
    (he : μ.map (projection u) = ν.map (projection u)) : μ = ν :=
  equal_of_positive hβ hm hμ hν (positive_law_of_projection he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement
end
