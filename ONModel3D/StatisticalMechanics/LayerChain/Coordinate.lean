module

public import ONModel3D.StatisticalMechanics.LayerChain.Strip
public import ONModel3D.StatisticalMechanics.CenterPlane.Projection

/-! Translate a conditional-mean identity on one row back to the original
coordinates of the moving root, center-plane/short.md, lines 26–30. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerChain

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open CenterPlane

variable {N : ℕ+} {β : ℝ} {μ ρ : ProbabilityMeasure (SpinConfiguration N)}
variable {x : Site} {i R : ℕ}

theorem integral_at_root (ht : IsTranslationInvariant μ) (x : Site)
    {F : SpinConfiguration N → ℝ} (hc : Continuous F) :
    (∫ σ, F σ ∂μ.toMeasure) = ∫ σ, F (shift x σ) ∂μ.toMeasure := by
  have he := integral_translate x μ hc
  rwa [(translationInvariant_iff _).mp ht] at he

theorem unshift (x : Site) (σ : SpinConfiguration N) : shift (-x) (shift x σ) = σ := by
  funext y
  simp [shift]

theorem condExp_strip (k : Fin 3) (ht : IsTranslationInvariant μ)
    (hg : IsGibbsState β μ) (hz : IsGibbsState 0 ρ)
    (hi : x k + 0 = -(R:ℤ) + i) (hle : i ≤ 2*R)
    (F : C(SpinConfiguration N,ℝ)) (A : C((cubeStack k R ht hg hz).Row,ℝ))
    (he : let D := cubeStack k R ht hg hz
      ∀ T : C(D.Row,ℝ), (∫ σ, F (shift x σ) * T (D.row i σ) ∂μ.toMeasure) =
        ∫ σ, A (D.row i σ) * T (D.row i σ) ∂μ.toMeasure) :
    let D := cubeStack k R ht hg hz
    μ.toMeasure[⇑F | observed N (strip k R x 0)] =ᵐ[μ.toMeasure]
      (fun σ => A (D.row i (shift (-x) σ))) := by
  let D := cubeStack k R ht hg hz
  have hc : Continuous (fun σ => A (D.row i (shift (-x) σ))) :=
    A.continuous.comp ((D.continuous_row i).comp (continuous_shift (-x)))
  refine condExp_eq_of_tests (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
    (measurable_observed hc.measurable (depends_strip k R ht hg hz hi hle A)) ?_
  intro G hG
  obtain ⟨T,hT⟩ := factor_strip k R ht hg hz hi G hG
  refine (integral_at_root ht x (F.continuous.mul G.continuous)).trans
    (Eq.trans ?_ (integral_at_root ht x (hc.mul G.continuous)).symm)
  simp only [Pi.mul_apply,unshift,hT]
  exact he T

end QFTModel.ONModel3D.StatisticalMechanics.LayerChain
end
