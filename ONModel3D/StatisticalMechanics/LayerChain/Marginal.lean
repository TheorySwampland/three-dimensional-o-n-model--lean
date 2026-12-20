module

public import ONModel3D.StatisticalMechanics.LayerChain.Pair
public import ONModel3D.StatisticalMechanics.BondTransform

/-! Both one-window marginals of the two-window density in
center-plane/short.md, lines 7–14. Full support upgrades the
identities against continuous tests to pointwise equalities. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerChain

open Filter MeasureTheory

theorem eq_of_density_tests {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (ρ : Measure X) [IsFiniteMeasure ρ]
    [ρ.IsOpenPosMeasure] {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ F : C(X, ℝ), (∫ x, F x * f x ∂ρ) = ∫ x, F x * g x ∂ρ) : f = g := by
  let F : C(X, ℝ) := ⟨fun x => f x - g x, hf.sub hg⟩
  have hsq : Continuous (fun x => (f x - g x)^2) := (hf.sub hg).pow 2
  have hz : (∫ x, (f x - g x)^2 ∂ρ) = 0 := by
    have hi (x) : (f x - g x)^2 = F x * f x - F x * g x := by
      rw [← mul_sub, sq]
      rfl
    simp_rw [hi]
    rw [integral_sub (f := fun x => F x * f x) (g := fun x => F x * g x)
      ((F.continuous.mul hf).integrable_of_hasCompactSupport (.of_compactSpace _))
      ((F.continuous.mul hg).integrable_of_hasCompactSupport (.of_compactSpace _)), he F, sub_self]
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (f x - g x))
    (hsq.integrable_of_hasCompactSupport (.of_compactSpace _))).mp hz
  have h := (hsq.ae_eq_iff_eq ρ continuous_zero).mp hae
  exact funext fun x => sub_eq_zero.mp (sq_eq_zero_iff.mp (congrFun h x))

variable {N : ℕ+} {B : Finset Site} {a : Site} {β : ℝ}
  {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem integral_pairDensity_right (hg : IsGibbsState β μ)
    (h : Disjoint B (B.image (fun x => x + a))) (x : Pattern N B) :
    (∫ y, pairDensity β μ B a h (x, y) ∂reference N B) = windowDensity N B (β, μ) x := by
  let p := pairDensity β μ B a h
  have hp : Continuous (fun x => ∫ y, p (x, y) ∂reference N B) := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := reference N B) (f := fun x y => p (x, y))
        p.continuous isCompact_univ
  have : (reference N B).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure (fun _ : ↥B => sphereLaw N)
  refine congrFun (eq_of_density_tests (reference N B) hp
    (windowDensity N B (β, μ)).continuous ?_) x
  intro F
  rw [← integral_windowDensity (resamplesWindow_of_gibbs hg B) F]
  have he := integral_pairDensity hg h (F.comp ⟨Prod.fst, continuous_fst⟩)
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, shiftRead_zero, integral_const_mul] at he
  exact he.symm

theorem integral_pairDensity_left (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ)
    (h : Disjoint B (B.image (fun x => x + a))) (y : Pattern N B) :
    (∫ x, pairDensity β μ B a h (x, y) ∂reference N B) = windowDensity N B (β, μ) y := by
  let p := pairDensity β μ B a h
  have hp : Continuous (fun y => ∫ x, p (x, y) ∂reference N B) := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := reference N B) (f := fun y x => p (x, y))
        (p.continuous.comp continuous_swap) isCompact_univ
  have : (reference N B).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure (fun _ : ↥B => sphereLaw N)
  refine congrFun (eq_of_density_tests (reference N B) hp
    (windowDensity N B (β, μ)).continuous ?_) y
  intro F
  rw [← integral_windowDensity (resamplesWindow_of_gibbs hg B) F]
  let G : C(Pattern N B × Pattern N B, ℝ) := F.comp ⟨Prod.snd, continuous_snd⟩
  have he := integral_pairDensity_prod hg h G
  rw [integral_prod_symm (fun z => G z * p z)
    ((G.continuous.mul p.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))] at he
  change (∫ σ, F (shiftRead B a σ) ∂μ.toMeasure) =
    ∫ y, ∫ x, F y * p (x, y) ∂reference N B ∂reference N B at he
  simp_rw [integral_const_mul] at he
  refine he.symm.trans ?_
  have hshift := integral_translate a μ (observe F).continuous
  rw [(translationInvariant_iff μ).mp ht a] at hshift
  have hs (σ : SpinConfiguration N) : F (shiftRead B a σ) = observe F (shift a σ) := by
    rw [← zero_add a, ← shiftRead_shift, shiftRead_zero, zero_add]
    rfl
  simp_rw [hs]
  exact hshift.symm

end QFTModel.ONModel3D.StatisticalMechanics.LayerChain
end
