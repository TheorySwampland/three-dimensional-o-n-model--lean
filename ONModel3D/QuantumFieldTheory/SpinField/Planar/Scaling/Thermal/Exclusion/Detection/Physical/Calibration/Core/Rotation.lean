module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Core.Support

/-! Fubini's theorem for the genuine interior matrix unit.
The rim coordinates factor from its coefficient exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Core

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Thermal.Exclusion.Detection.Positive (prior)
open Positive.Disk (Exterior anchor extension attach attach_inner coupling)
open Positive.Disk.Split (Mask Rim Core Outer Space Ensemble combine Operator actual inside)
open Positive.Rank (Patch)
open Positive.Cross.Plane (State)
open FixedCenter.Large.Projection (lift inner_lift)
open ContinuousLinearMap (adjoint adjoint_inner_left adjoint_inner_right)
open scoped Classical InnerProductSpace Topology

variable {h : ℕ} {S : Mask h}

open NonGaussian (betaChi)
open Equator.Plane (Bit place)
open Equator.Plane.Bridge (area Row in_area)
open Planar.Recovery.Plane.Sheet.Mirror (Gate gate)
open Positive.Disk.Split (separate)
open Angle (Within exchange address cell slide)

variable {s : Finset Bit} {x y : Row s}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    (hh : 1 ≤ h) (hs : Supported S s)

theorem split_integral (S : Mask h) {F : Positive.Config (Patch h) → ℝ}
    (hf : Integrable F (prior (Patch h))) :
    (∫ w, F w ∂prior (Patch h)) =
      ∫ z, ∫ u, F ((separate S).symm (z,u)) ∂prior (Core S) ∂prior (Rim S) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Patch h => Spin 2) S
  have hm : MeasurePreserving e.symm
      ((prior (Rim S)).prod (prior (Core S))) (prior (Patch h)) :=
    (measurePreserving_piEquivPiSubtypeProd (fun _ => sphereLaw 2) S).symm
  exact (hm.integral_comp e.symm.measurableEmbedding F).symm.trans
    (integral_prod _ (hm.integrable_comp_of_integrable hf))

theorem rotation_pair (B : Gate x y) (g k : Positive.Test (Rim S)) (f j : Positive.Test (Core S)) :
    ⟪lift (combine S g f),Angle.entry hν hh x y (lift (combine S k j))⟫_ℝ =
      ⟪lift g,lift k⟫_ℝ * ∫ u, hs.kernel B f j u ∂prior (Core S) := by
  let a := lift (combine S g f)
  let b := Angle.entry hν hh x y (lift (combine S k j))
  let F (w : Positive.Config (Patch h)) :=
    combine S g f w * (cell hs.within x).indicator (combine S k j ∘ slide h B) w
  have ha : ⇑a =ᵐ[prior (Patch h)] ⇑(combine S g f) := ContinuousMap.coeFn_toLp _ _
  have hb : ⇑b =ᵐ[prior (Patch h)] (cell hs.within x).indicator (combine S k j ∘ slide h B) :=
    (Angle.entry_lift hν hh hs.within B (combine S k j)).2
  have he : (fun w => ⟪a w,b w⟫_ℝ) =ᵐ[prior (Patch h)] F := by
    filter_upwards [ha,hb] with w hw hw'
    rw [Real.inner_apply,hw,hw']
  have hi := (L2.integrable_inner (𝕜 := ℝ) a b).congr he
  rw [L2.inner_def,integral_congr_ae he,split_integral S hi,inner_lift,← integral_mul_const]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun u => hs.factor B g k f j z u)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Core
end
