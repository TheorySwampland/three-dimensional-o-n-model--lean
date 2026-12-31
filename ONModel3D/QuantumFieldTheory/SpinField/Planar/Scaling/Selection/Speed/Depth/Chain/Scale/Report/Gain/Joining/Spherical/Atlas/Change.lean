module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Inverse
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! The common open part of two charts carries a smooth change
of coordinates with explicit smooth inverse. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open WithLp Matrix
open scoped RealInnerProductSpace ContDiff Topology Classical


variable {z w : Space} {x : Point 2}

theorem unit_smooth : ContDiff ℝ ∞ unit := by
  unfold unit
  simp only [radius_sq]
  fun_prop (disch := intro x; positivity)

theorem flat_smooth : ContDiff ℝ ∞ flat := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i <;> simp [flat] <;> fun_prop

theorem chart_smooth (z : Space) : ContDiff ℝ ∞ (chart z) := by
  have hu := unit_smooth
  have hf := flat_smooth
  exact (swing z).toContinuousLinearEquiv.contDiff.comp
    ((hu.smul hf).add (((contDiff_const.mul hu).sub contDiff_const).smul contDiff_const))

theorem chart_continuous (z : Space) : Continuous (chart z) := (chart_smooth z).continuous

theorem domain_open (z w : Space) : IsOpen (openDomain z w) :=
  isOpen_ne_fun (chart_continuous z) continuous_const

theorem chart_change (_hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hx : x ∈ openDomain z w) :
    chart w (change z w x) = chart z x :=
  chart_coord hw (chart_norm z x) hx

theorem change_mem (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hx : x ∈ openDomain z w) :
    change z w x ∈ openDomain w z := by
  change chart w (change z w x) ≠ -z
  rw [chart_change hz hw hx]
  exact chart_ne hz x

theorem change_inverse (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hx : x ∈ openDomain z w) :
    change w z (change z w x) = x := by
  change coord z (chart w (change z w x)) = x
  rw [chart_change hz hw hx,coord_chart]

theorem change_injOn (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    Set.InjOn (change z w) (openDomain z w) :=
  (show Set.LeftInvOn (change w z) (change z w) (openDomain z w)
    from fun _ => change_inverse hz hw).injOn

theorem change_smooth (_hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hx : x ∈ openDomain z w) :
    ContDiffAt ℝ ∞ (change z w) x := by
  have hd := (coord_denom hw (chart_norm z x) hx).ne'
  have hc (i : Fin 4) : ContDiff ℝ ∞ (fun x => swing w (chart z x) i) :=
    (contDiff_piLp 2).mp ((swing w).toContinuousLinearEquiv.contDiff.comp (chart_smooth z)) i
  refine contDiffAt_pi.mpr fun i => ?_
  exact (contDiffAt_const.mul (hc i.castSucc).contDiffAt).div
    (contDiffAt_const.add (hc 3).contDiffAt) hd

theorem change_diff (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hx : x ∈ openDomain z w) :
    DifferentiableAt ℝ (change z w) x :=
  (change_smooth hz hw hx).differentiableAt (by simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
