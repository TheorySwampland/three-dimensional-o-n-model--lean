module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.SignBoundary
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Orbit

/-! A Lipschitz cylinder test can be made increasing in the projected
signs by adding the sum of the observed heights times its Lipschitz bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Sign

open scoped NNReal

variable {N : ℕ+} {β : ℝ} {Λ S : Finset Site} {u : Spin N} {σ : SpinConfiguration N}
  {ν : ProbabilityMeasure (SpinConfiguration N)} {L : ℝ≥0}

def Increasing (u : Spin N) (F : C(Pattern N S,ℝ)) : Prop :=
  ∀ η ξ, (∀ i, foot u (η i) = foot u (ξ i)) →
    (∀ i, height u (η i) ≤ height u (ξ i)) → F η ≤ F ξ

def heightSum (u : Spin N) (S : Finset Site) : C(Pattern N S,ℝ) :=
  ⟨fun η => ∑ i, height u (η i),continuous_finsetSum _ fun i _ =>
    continuous_const.inner (𝕜 := ℝ) (continuous_subtypeVal.comp (continuous_apply i))⟩

theorem increasing_adjusted (u : Spin N) {F : C(Pattern N S,ℝ)} (hf : LipschitzWith L F) :
    Increasing u ((L:ℝ) • heightSum u S + F) := by
  intro η ξ he hh
  have hs : heightSum u S ξ - heightSum u S η =
      ∑ i, (height u (ξ i) - height u (η i)) := (Finset.sum_sub_distrib _ _).symm
  have hd : dist η ξ ≤ heightSum u S ξ - heightSum u S η := by
    rw [hs]
    have hn (i : ↥S) (_ : i ∈ Finset.univ) := sub_nonneg.mpr (hh i)
    apply (dist_pi_le_iff (Finset.sum_nonneg hn)).mpr
    intro i
    rw [dist_of_same_foot (he i) (hh i)]
    exact Finset.single_le_sum hn (Finset.mem_univ i)
  have h := (hf.dist_le_mul η ξ).trans (mul_le_mul_of_nonneg_left hd L.coe_nonneg)
  rw [Real.dist_eq] at h
  simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul]
  linarith only [le_of_abs_le h]

theorem compare_increasing (hβ : 0 ≤ β) (hσ : ∀ x, 0 ≤ height u (σ x))
    (hs : S ⊆ Λ) {F : C(Pattern N S,ℝ)} (hf : Increasing u F) :
    readings (rotateLaw (mirror u) (updateLaw β Λ σ)) (observe F) ≤
      readings (updateLaw β Λ σ) (observe F) := by
  let G : C(Pattern N Λ,ℝ) :=
    F.comp ⟨fun η i => η ⟨i.val,hs i.property⟩,
      continuous_pi fun i => continuous_apply (⟨i.val,hs i.property⟩ : ↥Λ)⟩
  have hG (η) : Monotone fun b => G (signs u η b) := by
    intro b c hbc
    let j := fun i : ↥S => (⟨i.val,hs i.property⟩ : ↥Λ)
    apply hf (fun i => signs u η b (j i)) (fun i => signs u η c (j i))
    · intro i
      exact (foot_signs u (η (j i)) (b (j i))).trans (foot_signs u (η (j i)) (c (j i))).symm
    · intro i
      exact height_flip_mono (height_upper u (η (j i))) (hbc (j i))
  have hfill (η : Pattern N Λ) (i : ↥S) : fillRegion Λ σ η i.val = η ⟨i.val,hs i.property⟩ := by
    rw [fillRegion,dite_eq_left (hs i.property)]
  let R := (observe F).comp ⟨rotateConfig (mirror u),(rotateConfig (mirror u)).continuous⟩
  have h₁ (η : Pattern N Λ) : R (fillRegion Λ σ η) = G (rotatePattern (mirror u) Λ η) := by
    apply congrArg F
    funext i
    exact congrArg (rotateSpin (mirror u)) (hfill η i)
  have h₂ (η : Pattern N Λ) : observe F (fillRegion Λ σ η) = G η :=
    congrArg F (funext (hfill η))
  rw [readings,readings,rotateLaw,ProbabilityMeasure.toMeasure_map,integral_map
    (rotateConfig _).measurable.aemeasurable (observe F).continuous.aestronglyMeasurable]
  change (∫ τ, R τ ∂(updateLaw β Λ σ).toMeasure) ≤ _
  rw [integral_updateLaw,integral_updateLaw,resample,resample]
  simp only [h₁,h₂]
  exact pattern_comparison hβ hσ G hG

theorem readings_adjusted (ν : ProbabilityMeasure (SpinConfiguration N))
    (u : Spin N) (F : C(Pattern N S,ℝ)) (c : ℝ) :
    readings ν (observe (c • heightSum u S + F)) =
      c * readings ν (observe (heightSum u S)) + readings ν (observe F) := by
  change (∫ σ, c * observe (heightSum u S) σ + observe F σ ∂ν.toMeasure) = _
  rw [integral_add (((observe (heightSum u S)).continuous.integrable_of_hasCompactSupport
    (.of_compactSpace _)).const_mul c)
    ((observe F).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)),integral_const_mul]
  rfl

theorem readings_height_mirror (ν : ProbabilityMeasure (SpinConfiguration N))
    (u : Spin N) (S : Finset Site) :
    readings (rotateLaw (mirror u) ν) (observe (heightSum u S)) =
      -readings ν (observe (heightSum u S)) := by
  rw [readings,readings,rotateLaw,ProbabilityMeasure.toMeasure_map,integral_map
    (rotateConfig _).measurable.aemeasurable (observe _).continuous.aestronglyMeasurable,
    ← integral_neg]
  apply integral_congr_ae
  filter_upwards with σ
  change (∑ i : ↥S, height u (rotateSpin (mirror u) (σ i.val))) = -∑ i : ↥S, height u (σ i.val)
  simp only [height_mirror,Finset.sum_neg_distrib]


theorem reading_mirror_le (hβ : 0 ≤ β) (hσ : ∀ x, 0 ≤ height u (σ x)) (hs : S ⊆ Λ)
    {F : C(Pattern N S,ℝ)} (hf : LipschitzWith L F) :
    readings (rotateLaw (mirror u) (updateLaw β Λ σ)) (observe F) -
      readings (updateLaw β Λ σ) (observe F) ≤
        2 * L * readings (updateLaw β Λ σ) (observe (heightSum u S)) := by
  have h := compare_increasing hβ hσ hs (increasing_adjusted u hf)
  rw [readings_adjusted,readings_adjusted,readings_height_mirror] at h
  linarith only [h]

theorem reading_mirror_bound (hβ : 0 ≤ β) (hσ : ∀ x, 0 ≤ height u (σ x)) (hs : S ⊆ Λ)
    {F : C(Pattern N S,ℝ)} (hf : LipschitzWith L F) :
    |readings (rotateLaw (mirror u) (updateLaw β Λ σ)) (observe F) -
      readings (updateLaw β Λ σ) (observe F)| ≤
        2 * L * readings (updateLaw β Λ σ) (observe (heightSum u S)) := by
  apply abs_le.mpr
  refine ⟨?_,reading_mirror_le hβ hσ hs hf⟩
  have h := reading_mirror_le hβ hσ hs (F := -F) hf.neg
  have he (ρ : ProbabilityMeasure (SpinConfiguration N)) :
      readings ρ (observe (-F)) = -readings ρ (observe F) := integral_neg (observe F)
  rw [he,he] at h
  linarith only [h]

theorem readings_heightSum (ν : ProbabilityMeasure (SpinConfiguration N))
    (u : Spin N) (S : Finset Site) :
    readings ν (observe (heightSum u S)) =
      ∑ i : ↥S, ⟪u.val,magnetization (translate i.val ν)⟫_ℝ := by
  change (∫ σ, ∑ i : ↥S, height u (σ i.val) ∂ν.toMeasure) = _
  have hi (i : ↥S) : Integrable (fun σ => height u (σ i.val)) ν.toMeasure :=
    (continuous_const.inner (𝕜 := ℝ) (continuous_spin N i.val)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [integral_finsetSum _ (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← readings_directionTest,readings,integral_translate _ _ (directionTest u.val).continuous]
  apply integral_congr_ae
  filter_upwards with σ
  change _ = height u (σ (i.val + 0))
  rw [add_zero]

end Sign

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
