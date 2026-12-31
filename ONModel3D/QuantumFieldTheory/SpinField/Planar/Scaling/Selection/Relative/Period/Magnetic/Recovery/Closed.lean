module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Apply
import Mathlib.Analysis.Normed.Group.Quotient

/-! Each real coordinate of an analytic germ in a closed subspace
remains in the subspace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery

open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open MvPowerSeries Filter
open Magnetic.Germ (specialize formal)
open scoped Topology

variable {ι X I : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {F : ι → MvPowerSeries ι ℝ} {n M : ℕ} (hn : n ≤ M)
    (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n) {x y : (ι → ℝ) → X}

theorem expand_mem {S : Submodule ℝ X} (hs : IsClosed (S : Set X)) (hx : AnalyticAt ℝ x 0)
    (he : ∀ᶠ z in 𝓝 0, x z ∈ S) (i : Index n) : expand hn ψ x i ∈ S := by
  let π := S.mkQL
  refine (Submodule.Quotient.mk_eq_zero S).mp (separate (π (expand hn ψ x i)) fun f => ?_)
  have hh : (f.comp π) ∘ x =ᶠ[𝓝 0] fun _ => (0:ℝ) := by
    filter_upwards [he] with z hz
    have hz' : π (x z) = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hz
    rw [Function.comp_apply,ContinuousLinearMap.comp_apply,hz',map_zero]
  change f.comp π (expand hn ψ x i) = _
  rw [expand_apply hn ψ hx]
  change component i (specialize ψ (formal ((f.comp π) ∘ x))) = _
  have hz := constant ψ 0 1
  rw [mul_one,zero_smul] at hz
  rw [Magnetic.Germ.congr hh,hz,map_zero]

theorem expand_eq {S : Submodule ℝ X} (hs : IsClosed (S : Set X))
    (C : I → X →L[ℝ] ℝ) (hc : ∀ a ∈ S, (∀ i, C i a = 0) → a = 0)
    (hx : AnalyticAt ℝ x 0) (hy : AnalyticAt ℝ y 0)
    (he : ∀ᶠ z in 𝓝 0, x z ∈ S) (hg : ∀ᶠ z in 𝓝 0, y z ∈ S)
    (ht : ∀ i, specialize ψ (formal (C i ∘ x)) = specialize ψ (formal (C i ∘ y))) :
    expand hn ψ x = expand hn ψ y := by
  funext j
  refine sub_eq_zero.mp (hc _ (S.sub_mem (expand_mem hn ψ hs hx he j)
    (expand_mem hn ψ hs hy hg j)) fun i => ?_)
  rw [map_sub,expand_apply hn ψ hx,expand_apply hn ψ hy]
  exact sub_eq_zero.mpr (congrArg (component j) (ht i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery
end
