module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Angle.Entry

/-! A change of digits strictly inside a mask leaves the rim
unchanged. The event selecting the corresponding matrix row
is also determined entirely by the interior coordinates. -/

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

open Equator.Plane (Bit place)
open Equator.Plane.Bridge (area Row in_area)
open Planar.Recovery.Plane.Sheet.Mirror (Gate gate)
open Positive.Disk.Split (separate)
open Angle (Within exchange address cell slide)

variable {s : Finset Bit} {x y : Row s}

/-- Every spin affected by the finite digit matrix is in the interior. -/
structure Supported (S : Mask h) (s : Finset Bit) : Prop where
  within : Within h s
  interior : ∀ i : Patch h, exchange i.val ∈ area s → ¬ S i

namespace Supported

variable (hs : Supported S s)

theorem address_core (i : s) : ¬ S (address hs.within i) := by
  apply hs.interior
  change exchange (exchange (place i.val.1)) ∈ area s
  rw [Angle.twice]
  exact in_area i

def event (x : Row s) : Set (Positive.Config (Core S)) :=
  {w | ∀ i : s, Equator.Plane.digit i.val.2 (w ⟨address hs.within i,hs.address_core i⟩) = x i}

theorem event_iff (x : Row s) (w : Positive.Config (Patch h)) :
    w ∈ cell hs.within x ↔ (separate S w).2 ∈ hs.event x := Iff.rfl

def modify (S : Mask h) (B : Gate x y) (w : Positive.Config (Core S)) (i : Core S) :=
  if exchange i.val.val ∈ area s then rotateSpin (B.rot (exchange i.val.val)) (w i)
    else w i

include hs in
theorem separate_slide (B : Gate x y) (w : Positive.Config (Patch h)) :
    separate S (slide h B w) = ((separate S w).1,modify S B (separate S w).2) := by
  refine Prod.ext ?_ rfl
  funext i
  have h₁ : exchange i.val.val ∉ area s := fun he => hs.interior _ he i.property
  change (if exchange i.val.val ∈ area s then _ else w i.val) = w i.val
  rw [ite_eq_right h₁]

def kernel (B : Gate x y) (f j : Positive.Test (Core S)) (u : Positive.Config (Core S)) : ℝ :=
  f u * (hs.event x).indicator (fun w => j (modify S B w)) u

theorem factor (B : Gate x y) (g k : Positive.Test (Rim S)) (f j : Positive.Test (Core S))
    (z : Outer S) (u : Positive.Config (Core S)) :
    let w := (separate S).symm (z,u)
    combine S g f w * (cell hs.within x).indicator (combine S k j ∘ slide h B) w =
      g z * k z * hs.kernel B f j u := by
  let w := (separate S).symm (z,u)
  have he : separate S w = (z,u) := (separate S).apply_symm_apply _
  have hw : w ∈ cell hs.within x ↔ u ∈ hs.event x := by rw [hs.event_iff,he]
  change g (separate S w).1 * f (separate S w).2 *
    (cell hs.within x).indicator (combine S k j ∘ slide h B) w = _
  rw [he,kernel]
  by_cases hm : w ∈ cell hs.within x
  · rw [Set.indicator_of_mem hm,Set.indicator_of_mem (hw.mp hm)]
    change g z * f u * (k (separate S (slide h B w)).1 * j (separate S (slide h B w)).2) = _
    rw [hs.separate_slide,he]
    exact mul_mul_mul_comm ..
  rw [Set.indicator_of_notMem hm,Set.indicator_of_notMem (mt hw.mpr hm),mul_zero,mul_zero,mul_zero]

end Supported

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Core
end
