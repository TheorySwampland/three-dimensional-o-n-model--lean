module

public import ONModel3D.StatisticalMechanics.Directional.Information
public import ONModel3D.StatisticalMechanics.Directional.Mixture
public import ONModel3D.StatisticalMechanics.Directional.Chain
public import ONModel3D.StatisticalMechanics.Directional.Entropy
public import ONModel3D.StatisticalMechanics.Directional.Variation
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Transfer the finite-window entropy and variation estimates by first
conditioning on the labels, then forgetting the labels. Here the two
errors are kept as the explicit averages of record functions. This is
ising-ii/random.md (3), line 114. -/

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

theorem entropy_recovery (hb : 0 ≤ β) (hg : IsGibbsState β μ) (hg' : IsGibbsState β ν)
    (hs : S ⊆ B) :
    Lateral.entropy β S μ ν ≤ M.entropy B μ ν +
      ∑ u, M.law B μ u * M.charge B S (M.extend B u) := by
  refine Directional.entropy_le hg hg' fun F hd he => ?_
  let G : C(SpinConfiguration N,ℝ) := ⟨_,F.continuous.rexp⟩
  let J (ρ : ProbabilityMeasure (SpinConfiguration N)) (u : M.Word B) :=
    (M.post B ρ (M.extend B u)).law.toMeasure
  let a (ρ : ProbabilityMeasure (SpinConfiguration N)) (u : M.Word B) := ∫ x, G x ∂J ρ u
  let H (u : M.Word B) := ∫ x, F x ∂J μ u
  have hh : DependsOn (⇑G) (S : Set Site) :=
    fun _ _ h => congrArg Real.exp (hd h)
  have hj (u : M.Word B) : Real.exp (H u) ≤ a μ u := by
    have : IsProbabilityMeasure (J μ u) := (M.post B μ (M.extend B u)).law.property
    exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ => Set.mem_univ _)
      (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      (G.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
  rw [← M.total_expectation B μ F.continuous]
  exact chain_le (M.law B μ) (M.law B ν) (a μ) (a ν) H (fun u => M.charge B S (M.extend B u))
    (M.law_pos _ _) (M.law_pos _ _) (M.sum_law _ _)
    ((M.total_expectation B ν G.continuous).trans_le he) hj
    (fun u => M.post_le hb hg hg' hs (M.extend B u) G hh (fun _ => (Real.exp_pos _).le))

theorem variation_recovery (hb : 0 ≤ β) (hg : IsGibbsState β μ) (hg' : IsGibbsState β ν)
    (hs : S ⊆ B) :
    CenterKernel.windowTV S μ ν ≤ M.variation B μ ν +
      ∑ u, M.law B μ u * M.price B S (M.extend B u) := by
  refine windowTV_le fun F hd hr => ?_
  let a (ρ : ProbabilityMeasure (SpinConfiguration N)) (u : M.Word B) :=
    ∫ x, F x ∂(M.post B ρ (M.extend B u)).law.toMeasure
  have ha (u : M.Word B) : a ν u ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨integral_nonneg (fun x => (hr x).1),?_⟩
    exact (integral_mono (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      (integrable_const 1) (fun x => (hr x).2)).trans_eq (by simp)
  rw [← M.total_expectation B μ F.continuous, ← M.total_expectation B ν F.continuous]
  exact Directional.variation_le (M.law B μ) (M.law B ν) (a μ) (a ν)
    (fun u => M.price B S (M.extend B u)) (fun _ => (M.law_pos _ _ _).le) ha
    (fun u => M.post_sub_le hb hg hg' hs (M.extend B u) F hd hr)

end Channel

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
