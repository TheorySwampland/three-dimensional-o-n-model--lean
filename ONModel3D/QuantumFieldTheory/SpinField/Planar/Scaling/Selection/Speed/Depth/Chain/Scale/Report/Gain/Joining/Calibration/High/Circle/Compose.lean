module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Kernel

/-! Composition of two operator arcs acts by composition on the
entire jet space, including inputs that were not given as arcs. -/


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

omit [CompleteSpace X] in
set_option maxHeartbeats 800000 in
theorem apply_comp {A : (ι → ℝ) → Y →L[ℝ] Z} {B : (ι → ℝ) → X →L[ℝ] Y}
    (ha : AnalyticAt ℝ A 0) (hb : AnalyticAt ℝ B 0) :
    Recovery.apply (expand hn ψ (fun z => (A z).comp (B z))) =
      (Recovery.apply (expand hn ψ A)).comp (Recovery.apply (expand hn ψ B)) := by
  refine ContinuousLinearMap.ext fun x => expand_ext fun g => ?_
  let T := ContinuousLinearMap.compL ℝ Y Z ℝ g
  have ht := (ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := Y →L[ℝ] Z)
    (F := Y →L[ℝ] ℝ) T (A 0)).comp ha
  have h := Full.probe_apply hn ψ ht hb x
  rw [expand_map hn ψ ha T] at h
  rw [ContinuousLinearMap.comp_apply,Power.swap,evaluate_apply]
  refine Eq.trans ?_ h.symm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [evaluate_expand hn ψ (analytic_comp ha hb),mul_comm]
  rfl


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
