module

public import ONModel3D.StatisticalMechanics.CenterPlane.Ratio
public import ONModel3D.StatisticalMechanics.CenterPlane.Vanishing
public import ONModel3D.StatisticalMechanics.CenterPlane.PinOrder

/-! Pointwise pin comparison and recovery from one completion per plane
configuration, as in center-plane/diamond.md, lines 38–55. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open MeasureTheory

variable {N : ℕ+} {k : Fin 3} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
  {D : Finset Site}

private theorem integral_ratio_test (z : Ratio N k) (R : C(SpinConfiguration N, ℝ))
    (hp : ∀ σ, 0 < R σ)
    (ha : AgreesOn (reweight μ.toMeasure R) (reweight (z.law ν) R) (D : Set Site))
    (F : C(Pattern N D, ℝ)) :
    (∫ σ, observe F σ * R σ ∂μ.toMeasure) =
      ∫ σ, observe F σ * R σ * z.val σ ∂ν.toMeasure := by
  have h := ha (observe F) (fun _ _ he => congrArg F (funext fun i => he i.val i.property))
  rwa [integral_reweight (fun σ => (hp σ).le), integral_reweight (fun σ => (hp σ).le),
    z.integral_law] at h

private theorem integrable_ratio_test (ν : ProbabilityMeasure (SpinConfiguration N))
    (z : Ratio N k) (R : C(SpinConfiguration N, ℝ)) (F : C(Pattern N D, ℝ)) :
    Integrable (fun σ => observe F σ * R σ * z.val σ) ν.toMeasure :=
  (z.integrable ν).bdd_mul (observe F * R).continuous.aestronglyMeasurable
    (ae_of_all _ (observe F * R).norm_coe_le_norm)

theorem pin_le_of_ratio (hg : IsGibbsState β μ) (hs : IsGibbsState β ν)
    (z : Ratio N k) (R : C(SpinConfiguration N, ℝ)) (hp : ∀ σ, 0 < R σ)
    (ha : AgreesOn (reweight μ.toMeasure R) (reweight (z.law ν) R) (D : Set Site)) :
    ∀ v, pin β μ D R v ≤ pin β ν D R v := by
  apply pin_le_of_tests hg hs
  intro F hF
  rw [integral_ratio_test z R hp ha F]
  apply integral_mono (integrable_ratio_test ν z R F)
    (g := fun σ => observe F σ * R σ)
    ((observe F * R).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
  intro σ
  exact mul_le_of_le_one_right (mul_nonneg (hF _) (hp σ).le) (z.bound σ).2

theorem ratio_eq_one_of_completion (hg : IsGibbsState β μ) (hs : IsGibbsState β ν)
    (z : Ratio N k) (R : C(SpinConfiguration N, ℝ)) (hp : ∀ σ, 0 < R σ)
    (ha : AgreesOn (reweight μ.toMeasure R) (reweight (z.law ν) R) (D : Set Site))
    (he : ∀ τ : SpinConfiguration N, ∃ σ : SpinConfiguration N, Set.EqOn σ τ (plane k) ∧
      pin β μ D R (fun y => σ y.val) = pin β ν D R (fun y => σ y.val)) :
    z.val =ᵐ[ν.toMeasure] 1 := by
  let B := D.filter (fun y => y k ≠ 0)
  let u := pin β ν D R - pin β μ D R
  let Z (σ : SpinConfiguration N) := 1 - z.val σ
  have hZ : DependsOn Z ((B : Set Site)ᶜ) := by
    intro σ τ h
    apply congrArg (fun t : ℝ => 1 - t)
    apply z.depends
    intro x hx
    exact h x (fun hb => (Finset.mem_filter.mp hb).2 hx)
  have hu (τ : SpinConfiguration N) : ∃ η : Pattern N B, observe u (fillRegion B τ η) = 0 := by
    obtain ⟨σ, hσ, hv⟩ := he τ
    let η : Pattern N B := fun x => σ x.val
    have heq : (fun y : ↥D => fillRegion B τ η y.val) = fun y => σ y.val := by
      funext y
      by_cases hy : y.val ∈ B
      · rw [fillRegion, dite_eq_left hy]
      · have hplane : y.val ∈ plane k := by
          by_contra hn
          exact hy (Finset.mem_filter.mpr ⟨y.property, hn⟩)
        rw [fillRegion, dite_eq_right hy]
        exact (hσ hplane).symm
    refine ⟨η, ?_⟩
    change u (fun y => fillRegion B τ η y.val) = 0
    rw [heq]
    exact sub_eq_zero.mpr hv.symm
  have hz : Z =ᵐ[ν.toMeasure] 0 := by
    refine ae_zero_of_completion hs B D R hp (measurable_const.sub z.measurable)
      ((integrable_const (1 : ℝ)).sub (z.integrable ν))
      (fun σ => sub_nonneg.mpr (z.bound σ).2) hZ u hu ?_
    intro F
    have hf : Integrable (fun σ => observe F σ * R σ) ν.toMeasure :=
      (observe F * R).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hi (ρ : ProbabilityMeasure (SpinConfiguration N)) :
        Integrable (fun v => F v * pin β ρ D R v) (reference N D) :=
      (F * pin β ρ D R).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    simp only [Z, u, ContinuousMap.sub_apply, mul_sub, mul_one]
    rw [integral_sub hf (integrable_ratio_test ν z R F), ← integral_ratio_test z R hp ha,
      integral_pin hs, integral_pin hg, integral_sub (hi ν) (hi μ)]
  filter_upwards [hz] with σ h
  exact (sub_eq_zero.mp h).symm

theorem integral_eq_of_completion (hg : IsGibbsState β μ) (hs : IsGibbsState β ν)
    (z : Ratio N k) (R : C(SpinConfiguration N, ℝ)) (hp : ∀ σ, 0 < R σ)
    (ha : AgreesOn (reweight μ.toMeasure R) (reweight (z.law ν) R) (D : Set Site))
    (he : ∀ τ : SpinConfiguration N, ∃ σ : SpinConfiguration N, Set.EqOn σ τ (plane k) ∧
      pin β μ D R (fun y => σ y.val) = pin β ν D R (fun y => σ y.val)) :
    (∫ σ, R σ ∂μ.toMeasure) = ∫ σ, R σ ∂ν.toMeasure := by
  have hz := ratio_eq_one_of_completion hg hs z R hp ha he
  have h := integral_ratio_test z R hp ha 1
  have hone (σ : SpinConfiguration N) : observe (1 : C(Pattern N D, ℝ)) σ = 1 := rfl
  simp only [hone, one_mul] at h
  refine h.trans (integral_congr_ae ?_)
  filter_upwards [hz] with σ hσ
  rw [hσ, Pi.one_apply, mul_one]

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
end
