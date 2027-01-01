module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Operator

/-! Pass identities of scalar arc evaluations through norm limits, coefficient by coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full

open UniqueCFT.Rigidity.Arc (RealJet QuotientRing)
open MvPowerSeries Finset Filter
open Magnetic.Germ (specialize formal)
open scoped Topology

variable {X ι : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {n M : ℕ}
    {Z : ι → MvPowerSeries ι ℝ} (hn : n ≤ M) (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n)
    {A B : (ι → ℝ) → X →L[ℝ] ℝ} {x : ℕ → X} {v : X}

include hn in
theorem extend_limit (ha : AnalyticAt ℝ A 0) (hb : AnalyticAt ℝ B 0)
    (hx : Tendsto x atTop (𝓝 v))
    (he : ∀ m, specialize ψ (formal (fun z => A z (x m))) =
      specialize ψ (formal (fun z => B z (x m)))) :
    specialize ψ (formal (fun z => A z v)) = specialize ψ (formal (fun z => B z v)) := by
  have hh (j : Index n) :
      expand hn ψ A j v = expand hn ψ B j v := by
    refine tendsto_nhds_unique
      (((expand hn ψ A j).continuous.tendsto v).comp hx |>.congr fun m => ?_)
      (((expand hn ψ B j).continuous.tendsto v).comp hx)
    exact (expand_apply hn ψ ha j (ContinuousLinearMap.apply ℝ ℝ (x m))).trans
      ((congrArg (component j) (he m)).trans
        (expand_apply hn ψ hb j (ContinuousLinearMap.apply ℝ ℝ (x m))).symm)
  rw [← test_expand hn ψ ha,← test_expand hn ψ hb]
  simp only [testAt,evaluate,ContinuousLinearMap.apply_apply,hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full
end
