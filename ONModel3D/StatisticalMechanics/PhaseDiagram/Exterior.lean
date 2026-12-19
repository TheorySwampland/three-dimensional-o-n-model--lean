module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Magnetization
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Invariant functions can be approximated in L¹ by continuous cylinder tests
outside any prescribed finite region. This is the invariant-to-tail direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {g : SpinConfiguration N → ℝ} {S T Λ : Finset Site}

/-- Fill the cube from the actual configuration and use a fixed exterior.
The result tends to the original configuration in the product topology. -/
theorem tendsto_truncation (τ σ : SpinConfiguration N) :
    Tendsto (fun r => fillRegion (box r) τ (fun i => σ i.val)) atTop (𝓝 σ) := by
  apply tendsto_pi_nhds.mpr
  intro x
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_subset_box {x}] with r hr
  rw [fillRegion, dite_eq_left (hr (Finset.mem_singleton_self x))]

theorem exists_cylinder_approximation (hg : Integrable g ν.toMeasure) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset Site) (F : C(Pattern N S, ℝ)),
      (∫ σ, ‖g σ - observe F σ‖ ∂ν.toMeasure) < ε := by
  obtain ⟨H,hH,_⟩ := hg.exists_boundedContinuous_integral_sub_le (half_pos hε)
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphereLaw N)
  let τ : SpinConfiguration N := fun _ => s
  let F (r : ℕ) : C(Pattern N (box r), ℝ) :=
    ⟨fun η => H (fillRegion (box r) τ η), H.continuous.comp (continuous_fill _ _)⟩
  have ht : Tendsto (fun r => ∫ σ, ‖g σ - observe (F r) σ‖ ∂ν.toMeasure)
      atTop (𝓝 (∫ σ, ‖g σ - H σ‖ ∂ν.toMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun σ => ‖g σ‖ + ‖H‖)
      (fun r => (hg.aestronglyMeasurable.sub (observe (F r)).continuous.aestronglyMeasurable).norm)
      (hg.norm.add (integrable_const _)) (fun r => Eventually.of_forall fun σ => ?_)
      (Eventually.of_forall fun σ => ?_)
    · rw [norm_norm]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (H.norm_coe_le_norm _))
    · exact (tendsto_const_nhds.sub
        ((H.continuous.tendsto σ).comp (tendsto_truncation τ σ))).norm
  obtain ⟨r,hr⟩ := (ht.eventually (gt_mem_nhds (hH.trans_lt (half_lt_self hε)))).exists
  exact ⟨box r,F r,hr⟩

theorem exists_move_disjoint (Λ S : Finset Site) : ∃ a : Site, Disjoint (move a S) Λ := by
  obtain ⟨a,ha⟩ := ((Λ ×ˢ S).image fun p => p.1 - p.2).exists_notMem
  refine ⟨a,Finset.disjoint_left.mpr ?_⟩
  intro x hx hl
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
  apply ha
  exact Finset.mem_image.mpr ⟨(a+y,y), Finset.mem_product.mpr ⟨hl,hy⟩,add_sub_cancel_right a y⟩

/-- Move the approximating cylinder off the resampling region. Invariance
modulo null sets suffices, without a common pointwise representative. -/
theorem exists_exterior_approximation (ht : IsTranslationInvariant ν)
    (hg : Integrable g ν.toMeasure)
    (hinv : ∀ a, ∀ᵐ σ ∂ν.toMeasure, g (shift a σ) = g σ) (Λ : Finset Site)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset Site) (F : C(Pattern N S, ℝ)), Disjoint S Λ ∧
      (∫ σ, ‖g σ - observe F σ‖ ∂ν.toMeasure) < ε := by
  obtain ⟨S,F,hF⟩ := exists_cylinder_approximation hg hε
  obtain ⟨a,ha⟩ := exists_move_disjoint Λ S
  let G : C(Pattern N (move a S), ℝ) :=
    ⟨fun η => F (fun i => η (moveIndex a S i)),
      F.continuous.comp (continuous_pi fun i => continuous_apply (moveIndex a S i))⟩
  refine ⟨move a S,G,ha,?_⟩
  let H := fun σ => ‖g σ - observe F σ‖
  have hH : AEStronglyMeasurable H ν.toMeasure :=
    (hg.aestronglyMeasurable.sub (observe F).continuous.aestronglyMeasurable).norm
  have he : (∫ σ, H (shift a σ) ∂ν.toMeasure) = ∫ σ, H σ ∂ν.toMeasure := by
    rw [← integral_map (φ := shift a) (ht a).aemeasurable
      (show AEStronglyMeasurable H (ν.toMeasure.map (shift a)) from
        by rw [show ν.toMeasure.map (shift a) = ν.toMeasure from (ht a).map_eq]; exact hH),
      show ν.toMeasure.map (shift a) = ν.toMeasure from (ht a).map_eq]
  refine lt_of_eq_of_lt (Eq.trans (integral_congr_ae ?_) he) hF
  filter_upwards [hinv a] with σ hσ
  dsimp only [H]
  rw [hσ]
  rfl

theorem exists_product_observe (F : C(Pattern N S, ℝ)) (G : C(Pattern N T, ℝ)) :
    ∃ H : C(Pattern N (S ∪ T), ℝ), observe H = observe F * observe G := by
  let left (i : ↥S) : ↥(S ∪ T) := ⟨i, Finset.mem_union_left _ i.property⟩
  let right (i : ↥T) : ↥(S ∪ T) := ⟨i, Finset.mem_union_right _ i.property⟩
  exact ⟨⟨fun η => F (fun i => η (left i)) * G (fun i => η (right i)),
    (F.continuous.comp (continuous_pi fun i => continuous_apply (left i))).mul
      (G.continuous.comp (continuous_pi fun i => continuous_apply (right i)))⟩, rfl⟩

theorem resample_mul_exterior (β : ℝ) (F : C(SpinConfiguration N, ℝ))
    (G : C(Pattern N T, ℝ)) (hd : Disjoint T Λ) (σ : SpinConfiguration N) :
    resample β Λ (F * observe G) σ = resample β Λ F σ * observe G σ := by
  have he (η : Pattern N Λ) : observe G (fillRegion Λ σ η) = observe G σ := by
    apply congrArg G
    funext i
    rw [fillRegion, dite_eq_right (Finset.disjoint_left.mp hd i.property)]
  simp only [resample, finiteExpectation, ContinuousMap.mul_apply, he]
  simp_rw [mul_right_comm _ (observe G σ), integral_mul_const]
  rw [mul_div_right_comm]

/-- Multiplying a local DLR equation by a continuous exterior test is allowed. -/
theorem integral_residual_exterior (hν : IsGibbsState β ν)
    (F : C(Pattern N S, ℝ)) (G : C(Pattern N T, ℝ)) (hd : Disjoint T Λ) :
    (∫ σ, (observe F σ - resample β Λ (observe F) σ) * observe G σ ∂ν.toMeasure) = 0 := by
  obtain ⟨H,hH⟩ := exists_product_observe F G
  have he := (isGibbsState_iff β ν).mp hν Λ (S ∪ T) H
  rw [hH] at he
  simp only [ContinuousMap.mul_apply, resample_mul_exterior _ _ G hd] at he
  simp only [sub_mul]
  rw [integral_sub, he, sub_self]
  · exact ((observe F).continuous.mul (observe G).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  · exact ((continuous_resample β Λ (observe F)).mul
      (observe G).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- An integrable translation-invariant weight can be inserted in a local DLR
identity. First move its cylinder approximation outside the resampling set. -/
theorem integral_residual_invariant (ht : IsTranslationInvariant ν) (hν : IsGibbsState β ν)
    (hg : Integrable g ν.toMeasure) (hinv : ∀ a, ∀ᵐ σ ∂ν.toMeasure, g (shift a σ) = g σ)
    (Λ : Finset Site) (F : C(Pattern N S, ℝ)) :
    (∫ σ, (observe F σ - resample β Λ (observe F) σ) * g σ ∂ν.toMeasure) = 0 := by
  let D : C(SpinConfiguration N, ℝ) := ⟨_, (observe F).continuous.sub
    (continuous_resample β Λ (observe F))⟩
  change (∫ σ, D σ * g σ ∂ν.toMeasure) = 0
  apply norm_le_zero_iff.mp
  apply le_of_forall_pos_le_add
  intro ε hε
  have hd : 0 < ‖D‖ + 1 := by positivity
  obtain ⟨T,G,hdj,hclose⟩ := exists_exterior_approximation ht hg hinv Λ (div_pos hε hd)
  have hz : (∫ σ, D σ * observe G σ ∂ν.toMeasure) = 0 :=
    integral_residual_exterior hν F G hdj
  have hi := hg.bdd_mul D.continuous.aestronglyMeasurable
    (Eventually.of_forall D.norm_coe_le_norm)
  have hj : Integrable (fun σ => D σ * observe G σ) ν.toMeasure :=
    (D.continuous.mul (observe G).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hk : Integrable (fun σ => ‖g σ - observe G σ‖) ν.toMeasure :=
    (hg.sub ((observe G).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))).norm
  rw [zero_add]
  calc
    _ = ‖∫ σ, D σ * g σ - D σ * observe G σ ∂ν.toMeasure‖ := by
      rw [integral_sub hi hj, hz, sub_zero]
    _ ≤ ∫ σ, (‖D‖ + 1) * ‖g σ - observe G σ‖ ∂ν.toMeasure := by
      apply norm_integral_le_of_norm_le (hk.const_mul _)
      filter_upwards with σ
      rw [← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_right ((D.norm_coe_le_norm σ).trans
        (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _)
    _ ≤ ε := by
      rw [integral_const_mul, mul_comm]
      exact ((lt_div_iff₀ hd).mp hclose).le

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
