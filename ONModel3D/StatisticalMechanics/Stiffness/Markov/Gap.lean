module

public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Result
public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Overlap

/-! The squared distance between the predictions from a whole plane and from a
part of it is the reflected pairing minus the pairing of the predictions from
the part. For a sum of readings it is a double sum of such differences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov

open Filter MeasureTheory CenterPlane

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i : Fin 3} {c : ℤ}
  {S : Set Site}

/-- The mirror image of a reading. -/
def image (i : Fin 3) (c : ℤ) (F : C(SpinConfiguration N,ℝ)) : C(SpinConfiguration N,ℝ) :=
  F.comp (reindex (mirror i c))

theorem given_image (hβ : 0 < β) (h : IsPhase β ν) (hS : S ⊆ level i c)
    (F : C(SpinConfiguration N,ℝ)) : given ν S (image i c F) =ᵐ[ν.toMeasure] given ν S F := by
  have hs (x : Site) : mirror i c x ∈ S ↔ x ∈ S := by
    constructor
    · intro hx
      have hl : mirror i c x ∈ level i c := hS hx
      have hx' : x ∈ level i c := by
        change mirror i c x i = c at hl
        rw [mirror_apply] at hl
        change x i = c
        omega
      rwa [mirror_level hx'] at hx
    · intro hx
      rwa [mirror_level (hS hx)]
  refine (condExp_reindex (mirror i c) (mirror_preserving hβ h i c) hs (integrable F ν)).trans
    (.of_forall fun σ => ?_)
  exact (dependsOn_of_observed (stronglyMeasurable_condExp (m := observed N S)
    (μ := ν.toMeasure) (f := ⇑F)).measurable) fun x hx => congrArg σ (mirror_level (hS hx))

theorem overlap_image (hβ : 0 < β) (h : IsPhase β ν) (hS : S ⊆ level i c)
    (F G : C(SpinConfiguration N,ℝ)) : overlap ν S (image i c F) G = overlap ν S F G := by
  refine integral_congr_ae ?_
  filter_upwards [given_image hβ h hS F] with σ hσ
  rw [hσ]

theorem overlap_level (hβ : 0 < β) (h : IsPhase β ν) {F G : C(SpinConfiguration N,ℝ)}
    (hF : DependsOn (⇑F) (lower i c)) (hG : DependsOn (⇑G) (lower i c)) :
    overlap ν (level i c) F G = ∫ σ, image i c F σ * G σ ∂ν.toMeasure :=
  (integral_mirror_mul hβ h (F.continuous.memLp_of_hasCompactSupport (.of_compactSpace _))
    (stronglyMeasurable_of_dependsOn hF)
    (G.continuous.memLp_of_hasCompactSupport (.of_compactSpace _))
    (stronglyMeasurable_of_dependsOn hG)).symm

/-- A bound for all pairs of readings gives one for their weighted sum. -/
theorem gap_le (hβ : 0 < β) (h : IsPhase β ν) (hS : S ⊆ level i c) {ι : Type*} [Fintype ι]
    (b : ι → ℝ) (F : ι → C(SpinConfiguration N,ℝ)) (hF : ∀ a, DependsOn (⇑(F a)) (lower i c))
    {ε : ℝ} (hε : ∀ a a', |(∫ σ, image i c (F a) σ * F a' σ ∂ν.toMeasure) -
      overlap ν S (image i c (F a)) (F a')| ≤ ε) :
    (∫ σ, (given ν (level i c) (⇑(∑ a, b a • F a)) σ - given ν S (⇑(∑ a, b a • F a)) σ) ^ 2
      ∂ν.toMeasure) ≤ ε * (∑ a, |b a|) ^ 2 := by
  rw [integral_gain_sq hS,overlap_sum,overlap_sum,← Finset.sum_sub_distrib,sq,Finset.sum_mul_sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun a' _ => ?_
  rw [overlap_level hβ h (hF a) (hF a'),← overlap_image hβ h hS (F a) (F a'),← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hε a a') (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov
end
