module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Orbit

/-! Jet evaluation sees only the germ of the operator. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle

open Critical Network Network.Flow Network.Flow.Slot Filter
open scoped Topology Ring

open Letter.Period.Magnetic Letter.Period.Magnetic.Recovery
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)

variable {ι X Y Z : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {n M : ℕ} {f : ι → MvPowerSeries ι ℝ}
    (hn : n ≤ M) (ψ : QuotientRing ι f M →ₐ[ℝ] RealJet n)

theorem expand_near {a b : (ι → ℝ) → X} (ha : AnalyticAt ℝ a 0)
    (hb : AnalyticAt ℝ b 0) (h : a =ᶠ[𝓝 0] b) : expand hn ψ a = expand hn ψ b := by
  refine expand_ext fun L => ?_
  rw [evaluate_expand hn ψ ha,evaluate_expand hn ψ hb]
  change Germ.specialize ψ (Germ.formal (L ∘ a)) = Germ.specialize ψ (Germ.formal (L ∘ b))
  exact congrArg (Germ.specialize ψ) (Germ.congr (h.fun_comp L))

theorem apply_near_sum {a b c : (ι → ℝ) → X →L[ℝ] X}
    (ha : AnalyticAt ℝ a 0) (hb : AnalyticAt ℝ b 0) (hc : AnalyticAt ℝ c 0)
    (h : a =ᶠ[𝓝 0] fun z => b z + c z) :
    Recovery.apply (expand hn ψ a) =
      Recovery.apply (expand hn ψ b) + Recovery.apply (expand hn ψ c) := by
  rw [expand_near hn ψ ha (b := fun z => b z + c z) (hb.add hc) h,
    expand_add hn ψ hb hc,Power.apply_add]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
