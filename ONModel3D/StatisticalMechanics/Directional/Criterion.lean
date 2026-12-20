module

public import ONModel3D.StatisticalMechanics.Directional.Finite
public import ONModel3D.StatisticalMechanics.Directional.Temperature

/-! Equality criterion for the original, unrestricted Gibbs states. The
remaining question is equality of their unconditioned reported laws.
See ising-ii/random.md, lines 23–34. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open Filter
open scoped Topology

open MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ}

namespace Channel

variable (M : Channel N β) {U B S : Finset Site} {i j : Site} {b b' : Boundary N}
    {σ τ : SpinConfiguration N} {F : SpinConfiguration N → ℝ}
    {μ ν : ProbabilityMeasure (SpinConfiguration N)}

theorem eq_of_variation (hb : 0 ≤ β) (hg : IsGibbsState β μ) (hg' : IsGibbsState β ν)
    (ht : Tendsto (fun L => M.variation (box L) μ ν) atTop (𝓝 0)) : μ = ν := by
  obtain ⟨C,c,_,hc,h⟩ := M.comparison hb
  refine ext_of_observe fun S F => ?_
  have hs : CenterKernel.windowTV S μ ν ≤ 0 := by
    have hl := ht.add (error_box C hc S)
    rw [add_zero] at hl
    exact ge_of_tendsto hl ((eventually_subset_box S).mono fun L hL => (h _ _ hL μ ν hg hg').2)
  have he := le_antisymm hs (div_nonneg tvDist_nonneg (by norm_num))
  have hz := CenterKernel.test_le_tv S μ ν (observe F)
    (fun _ _ h => congrArg F (funext fun i => h i.val i.property))
  rw [he,mul_zero,abs_nonpos_iff,sub_eq_zero] at hz
  exact hz

theorem eq_iff_reports (hb : 0 ≤ β) (hg : IsGibbsState β μ) (hg' : IsGibbsState β ν) :
    μ = ν ↔ ∀ L : ℕ, M.law (box L) μ = M.law (box L) ν := by
  refine ⟨fun h _ => h ▸ rfl, fun h => M.eq_of_variation hb hg hg' ?_⟩
  simp only [variation,h,sub_self,max_self,Finset.sum_const_zero]
  exact tendsto_const_nhds

end Channel

open PhaseDiagram

theorem critical_eq_iff_reports (hN : 2 ≤ N.val) :
    ∃ M : Channel N (criticalBeta N),
      ∀ μ : ProbabilityMeasure (SpinConfiguration N), IsGibbsState (criticalBeta N) μ →
        (μ = isotropicState N (criticalBeta N) ↔
          ∀ L : ℕ, M.law (box L) μ = M.law (box L) (isotropicState N (criticalBeta N))) := by
  obtain ⟨M⟩ := critical_channel hN
  exact ⟨M,fun _ hg => M.eq_iff_reports (criticalBeta_pos N).le hg
    (isotropicState_spec N _).2.1⟩

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
