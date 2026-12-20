module

public import ONModel3D.StatisticalMechanics.LayerChain.Triple
public import ONModel3D.StatisticalMechanics.LayerChain.Coordinate
public import ONModel3D.StatisticalMechanics.LayerChain.Approximation
public import ONModel3D.StatisticalMechanics.LayerChain.Product

/-! The conditional product in the coordinates of each interior root,
center-plane/short.md, lines 26–29. The middle conditioning region is the
actual translated finite row, including portions off the centered square. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerChain

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open CenterPlane

variable {N : ℕ+} {β : ℝ} {μ ρ : ProbabilityMeasure (SpinConfiguration N)}
variable {x : Site} {n : ℕ}

theorem strip_formula (k : Fin 3) (ht : IsTranslationInvariant μ)
    (hg : IsGibbsState β μ) (hz : IsGibbsState 0 ρ) (hx : x ∈ box n)
    (F G H : C(SpinConfiguration N,ℝ))
    (hF : DependsOn (⇑F) (strip k (2*n+1) x (-1)))
    (hG : DependsOn (⇑G) (strip k (2*n+1) x 0))
    (hH : DependsOn (⇑H) (strip k (2*n+1) x 1)) :
    (∫ σ, F (shift x σ) * G (shift x σ) * H (shift x σ)
        ∂(approximation k (2*n) ht hg hz).toMeasure) =
      conditionalProduct μ.toMeasure (observed N (strip k (2*n+1) x 0)) F G H := by
  let R := 2*n+1
  let D := cubeStack k R ht hg hz
  obtain ⟨i,hi,h₀⟩ := interior_index k hx
  have h₁ : x k + 0 = -(R : ℤ) + ↑(i+1 : ℕ) := by unfold R; omega
  have h₂ : x k + 1 = -(R : ℤ) + ↑(i+2 : ℕ) := by unfold R; omega
  obtain ⟨A,hA⟩ := factor_strip k R ht hg hz h₀ F hF
  obtain ⟨B,hB⟩ := factor_strip k R ht hg hz h₁ G hG
  obtain ⟨C,hC⟩ := factor_strip k R ht hg hz h₂ H hH
  have hle : i+1 ≤ 2*R := by unfold R; omega
  have hleft : μ.toMeasure[⇑F | observed N (strip k R x 0)] =ᵐ[μ.toMeasure]
      fun σ => D.before A (D.row (i+1) (shift (-x) σ)) := by
    refine condExp_strip k ht hg hz h₁ hle F (D.before A) ?_
    dsimp only
    intro T
    simp only [hA]
    exact D.integral_before i A T
  have hright : μ.toMeasure[⇑H | observed N (strip k R x 0)] =ᵐ[μ.toMeasure]
      fun σ => D.after C (D.row (i+1) (shift (-x) σ)) := by
    refine condExp_strip k ht hg hz h₁ hle H (D.after C) ?_
    dsimp only
    intro T
    simp only [hC]
    exact D.integral_after (i+1) C T
  let T (σ : SpinConfiguration N) :=
    D.before A (D.row (i+1) (shift (-x) σ)) * G σ * D.after C (D.row (i+1) (shift (-x) σ))
  have hc : Continuous T :=
    (((D.before A).continuous.comp ((D.continuous_row (i+1)).comp (continuous_shift _))).mul
      G.continuous).mul ((D.after C).continuous.comp
        ((D.continuous_row (i+1)).comp (continuous_shift _)))
  have he : conditionalProduct μ.toMeasure (observed N (strip k R x 0)) F G H = ∫ σ, T σ ∂μ.toMeasure := by
    apply integral_congr_ae
    filter_upwards [hleft,hright] with σ hl hr
    simp only [T,hl,hr]
  refine Eq.trans ?_ (he.trans (integral_at_root ht x hc)).symm
  simp only [hA,hB,hC,T,unshift]
  exact D.law_triple hi A B C

end QFTModel.ONModel3D.StatisticalMechanics.LayerChain
end
