module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Background

/-! Read a finite linear combination of analytic rows coefficient by coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full

open UniqueCFT.Rigidity.Arc (RealJet QuotientRing)
open MvPowerSeries Finset Filter
open Local (letter)
open scoped Classical Topology

variable {X ι I : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Fintype ι] [DecidableEq ι] {n M : ℕ}
    {Z : ι → MvPowerSeries ι ℝ} (hn : n ≤ M) (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n)

theorem expand_congr {x y : (ι → ℝ) → X} (hx : AnalyticAt ℝ x 0)
    (he : x =ᶠ[𝓝 0] y) : expand hn ψ x = expand hn ψ y := by
  have hy := hx.congr he
  refine expand_ext fun f => ?_
  rw [evaluate_expand hn ψ hx,evaluate_expand hn ψ hy]
  simp only [Magnetic.Germ.sample,Magnetic.Germ.congr (he.fun_comp f)]

theorem expand_smul (r : ℝ) {x : (ι → ℝ) → X} (hx : AnalyticAt ℝ x 0) :
    expand hn ψ (fun z => r • x z) = r • expand hn ψ x :=
  expand_map hn ψ hx (r • ContinuousLinearMap.id ℝ X)

variable [Fintype I] {Y : (ι → ℝ) → I → X}

theorem expand_projection (hy : AnalyticAt ℝ Y 0) (a : I) :
    expand hn ψ (fun z => Y z a) = fun j => expand hn ψ Y j a :=
  expand_map hn ψ hy (ContinuousLinearMap.proj a)

theorem expand_letter {κ : Type} {F : Network.Flow.Frame κ} {q : ℝ}
    {U : (ι → ℝ) → I → Network.Flow.Slot.Mass F q} (hu : AnalyticAt ℝ U 0) (a : I) :
    expand hn ψ (fun z => U z a) = letter (expand hn ψ U) a :=
  expand_projection hn ψ hu a

theorem expand_sum {x : I → (ι → ℝ) → X} (hx : ∀ i, AnalyticAt ℝ (x i) 0) :
    expand hn ψ (fun z => ∑ i, x i z) = ∑ i, expand hn ψ (x i) := by
  let Y := fun z i => x i z
  have hy : AnalyticAt ℝ Y 0 := AnalyticAt.pi hx
  let L : (I → X) →L[ℝ] X := ∑ i, ContinuousLinearMap.proj i
  have hl (w : I → X) : L w = ∑ i, w i := by unfold L; rw [_root_.sum_apply]; rfl
  have he : (fun z => ∑ i, x i z) = L ∘ Y := funext fun z => (hl (Y z)).symm
  rw [he,expand_map hn ψ hy]
  funext j
  rw [hl,Finset.sum_apply]
  exact sum_congr rfl fun i _ => congrFun (expand_projection hn ψ hy i).symm j

theorem expand_weighted {x : I → (ι → ℝ) → X} (r : I → ℝ) (hx : ∀ i, AnalyticAt ℝ (x i) 0) :
    expand hn ψ (fun z => ∑ i, r i • x i z) = ∑ i, r i • expand hn ψ (x i) := by
  rw [expand_sum hn ψ (x := fun i z => r i • x i z)
    (fun i => analyticAt_const.smul (hx i))]
  exact sum_congr rfl fun i _ => expand_smul hn ψ _ (hx i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full
end
