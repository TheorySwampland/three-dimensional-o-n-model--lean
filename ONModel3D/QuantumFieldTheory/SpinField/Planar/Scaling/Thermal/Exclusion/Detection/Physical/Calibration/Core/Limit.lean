module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Core.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Product

/-! Weak row convergence of finite truncations preserves all the
interior matrix identities, including the exact support bound. -/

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

open Equator.Loop.Time.Light

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {i : ℕ} {X : Ultra.operators Wave.Layer} {B : Finset UniqueCFT.Entropy.Sweep.Site}

def Inside (S : Mask h) (B : Finset UniqueCFT.Entropy.Sweep.Site) : Prop :=
  ∀ v ∈ B, ∃ hv : exchange (place v) ∈ Positive.square h, ¬ S ⟨_,hv⟩

theorem Inside.block (hb : Inside S B) (m : ℕ) : Supported S (Equator.Plane.block m B) := by
  constructor
  · intro v hv
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
    exact (hb _ (Finset.mem_product.mp ha).1).choose
  intro v hv
  obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hv
  obtain ⟨ht,hv⟩ := hb _ (Finset.mem_product.mp ha).1
  have he' : (⟨_,ht⟩ : Patch h) = v := Subtype.ext ((congrArg exchange he).trans (Angle.twice _))
  rwa [← he']

include hW in
theorem row_interior (hh : 1 ≤ h) (hX : Plane.rowOn W X i B) (hb : Inside S B) :
    Interior S (reduction hν W X i) := by
  obtain ⟨K,hK⟩ := X.property
  obtain ⟨T,hT,ht⟩ := Edge.truncations hν hW hX hK
  have hm := Edge.truncated_weak hν hW hK ht (fun d => Edge.Fixed.bound hν (hT d))
  refine Interior.limits (T := fun n => realPlane hν (T n)) ?_ ?_
  · intro n
    obtain ⟨m,M,_,he⟩ := hT n
    rw [← he]
    exact interior_matrix hν hh (hb.block m) M
  intro x y
  simp only [reduction,realPlane_inner]
  exact (Complex.continuous_re.tendsto _).comp (hm _ _)

include hW in
theorem row_actual (hh : 1 ≤ h) (hX : Plane.rowOn W X i B) (hb : Inside S B)
    (hn : ∀ p, ‖X.val p‖ ≤ 1) :
    ∃ Y : Operator S, actual hh Y = reduction hν W X i :=
  (row_interior hν hW hh hX hb).actual_operator hh (reduction_norm hν W X hn i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Core
end
