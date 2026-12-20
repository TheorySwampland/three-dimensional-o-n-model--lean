module

public import ONModel3D.StatisticalMechanics.Directional.Information
public import ONModel3D.StatisticalMechanics.Lateral.Entropy
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The same-window data processing inequality for relative entropy
in ising-ii/random.md, line 32. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional.Channel

open MeasureTheory

variable {N : ℕ+} {β : ℝ} (M : Channel N β) {μ ν : ProbabilityMeasure (SpinConfiguration N)}

theorem entropy_le_window (B : Finset Site) (hg : IsGibbsState β μ) (hg' : IsGibbsState β ν) :
    M.entropy B μ ν ≤ Lateral.entropy β B μ ν := by
  let f (u : M.Word B) := Real.log (M.law B μ u) - Real.log (M.law B ν u)
  let H (g : M.Word B → ℝ) (σ : SpinConfiguration N) :=
    ∑ u, M.likelihood B (M.extend B u) σ * g u
  have hc (g) : Continuous (H g) :=
    continuous_finsetSum _ fun u _ => (M.likelihood_continuous B (M.extend B u)).mul continuous_const
  have hd : DependsOn (H f) (B : Set Site) := by
    intro σ τ he
    exact Finset.sum_congr rfl fun u _ =>
      congrArg (· * f u) (M.observation_depends B (M.extend B u) he)
  have hj (σ : SpinConfiguration N) : Real.exp (H f σ) ≤ H (Real.exp ∘ f) σ := by
    simpa only [H, Function.comp_apply, smul_eq_mul] using
      convexOn_exp.map_sum_le (p := f) (w := fun u => M.likelihood B (M.extend B u) σ)
        (fun u _ => (M.likelihood_pos B (M.extend B u) σ).le) (M.sum_likelihood B σ)
        (fun _ _ => Set.mem_univ _)
  have he : (∫ σ, Real.exp (H f σ) ∂ν.toMeasure) ≤ Real.exp 0 := by
    refine (integral_mono ((hc f).rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
      ((hc (Real.exp ∘ f)).integrable_of_hasCompactSupport (.of_compactSpace _)) hj).trans_eq ?_
    unfold H
    rw [← M.law_test, Real.exp_zero, ← M.sum_law B μ]
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp only [Function.comp_apply, f]
    rw [Real.exp_sub, Real.exp_log (M.law_pos B μ u),
      Real.exp_log (M.law_pos B ν u), mul_div_cancel₀ _ (M.law_pos B ν u).ne']
  rw [entropy, M.law_test]
  simpa only [zero_add] using Lateral.integral_le_entropy
    (resamplesWindow_of_gibbs hg B) (resamplesWindow_of_gibbs hg' B) (hc f) hd he

end QFTModel.ONModel3D.StatisticalMechanics.Directional.Channel
