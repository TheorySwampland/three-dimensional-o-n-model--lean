module

public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Side

/-! In a homogeneous phase of maximal magnetization, the spins of one lattice
plane make the two closed sides conditionally independent, and conditional
means of mirror images agree. The reflected pairing of a reading of one side
is therefore the second moment of its conditional mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov

open Filter MeasureTheory CenterPlane

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i : Fin 3} {c : ℤ}
  {F G : SpinConfiguration N → ℝ}

/-- Given a lattice plane, the two closed sides are independent. -/
theorem given_mul (hβ : 0 < β) (h : IsPhase β ν)
    (hF : Integrable F ν.toMeasure) (hFm : StronglyMeasurable[observed N (lower i c)] F)
    (hG : Integrable G ν.toMeasure) (hGm : StronglyMeasurable[observed N (upper i c)] G)
    (hi : Integrable (F * G) ν.toMeasure) :
    given ν (level i c) (F * G) =ᵐ[ν.toMeasure] given ν (level i c) F * given ν (level i c) G := by
  have h₁ : given ν (upper i c) (F * G) =ᵐ[ν.toMeasure] given ν (level i c) F * G :=
    (condExp_mul_of_stronglyMeasurable_right hGm hi hF).trans
      ((given_upper hβ h i c hF hFm).mul (EventuallyEq.refl _ G))
  have h₂ : Integrable (given ν (level i c) F * G) ν.toMeasure := integrable_condExp.congr h₁
  exact (condExp_condExp_of_le (observed_mono (level_subset_upper i c))
    (observed_le N (upper i c))).symm.trans ((condExp_congr_ae h₁).trans
      (condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp h₂ hG))

/-- A reading and its mirror image have the same mean given the plane. -/
theorem given_mirror (hβ : 0 < β) (h : IsPhase β ν) (hF : Integrable F ν.toMeasure) :
    given ν (level i c) (fun σ => F (reindex (mirror i c) σ)) =ᵐ[ν.toMeasure]
      given ν (level i c) F := by
  have hs (x : Site) : mirror i c x ∈ level i c ↔ x ∈ level i c := by
    change mirror i c x i = c ↔ x i = c
    rw [mirror_apply]
    omega
  refine (condExp_reindex (mirror i c) (mirror_preserving hβ h i c) hs hF).trans ?_
  refine .of_forall fun σ => ?_
  exact (dependsOn_of_observed (stronglyMeasurable_condExp (m := observed N (level i c))
    (μ := ν.toMeasure) (f := F)).measurable) fun x hx => congrArg σ (mirror_level hx)

theorem mirror_measurable (hF : StronglyMeasurable[observed N (lower i c)] F) :
    StronglyMeasurable[observed N (upper i c)] fun σ => F (reindex (mirror i c) σ) :=
  hF.comp_measurable (measurable_reindex fun x => by
    change c ≤ mirror i c x i ↔ x i ≤ c
    rw [mirror_apply]
    omega)

/-- The pairing with a mirror image is the pairing of the conditional means. -/
theorem integral_mirror_mul (hβ : 0 < β) (h : IsPhase β ν)
    (hF : MemLp F 2 ν.toMeasure) (hFm : StronglyMeasurable[observed N (lower i c)] F)
    (hG : MemLp G 2 ν.toMeasure) (hGm : StronglyMeasurable[observed N (lower i c)] G) :
    (∫ σ, F (reindex (mirror i c) σ) * G σ ∂ν.toMeasure) =
      ∫ σ, given ν (level i c) F σ * given ν (level i c) G σ ∂ν.toMeasure := by
  let F' (σ : SpinConfiguration N) := F (reindex (mirror i c) σ)
  have hF' : MemLp F' 2 ν.toMeasure := hF.comp_measurePreserving (mirror_preserving hβ h i c)
  have hi : Integrable F' ν.toMeasure := hF'.integrable one_le_two
  have hj : Integrable G ν.toMeasure := hG.integrable one_le_two
  have he : given ν (level i c) (G * F') =ᵐ[ν.toMeasure]
      given ν (level i c) F * given ν (level i c) G := by
    refine (given_mul hβ h hj hGm hi (mirror_measurable hFm) (hG.integrable_mul hF')).trans ?_
    filter_upwards [given_mirror hβ h (i := i) (c := c) (hF.integrable one_le_two)] with σ hσ
    rw [Pi.mul_apply,Pi.mul_apply,hσ,mul_comm]
  refine Eq.trans ?_ (integral_congr_ae he)
  refine Eq.trans ?_ (integral_condExp (observed_le N (level i c))).symm
  exact integral_congr_ae (.of_forall fun σ => mul_comm _ _)

theorem integral_mirror_sq (hβ : 0 < β) (h : IsPhase β ν)
    (hF : MemLp F 2 ν.toMeasure) (hFm : StronglyMeasurable[observed N (lower i c)] F) :
    (∫ σ, F (reindex (mirror i c) σ) * F σ ∂ν.toMeasure) =
      ∫ σ, given ν (level i c) F σ ^ 2 ∂ν.toMeasure := by
  simpa only [sq] using integral_mirror_mul hβ h hF hFm hF hFm

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov
end
