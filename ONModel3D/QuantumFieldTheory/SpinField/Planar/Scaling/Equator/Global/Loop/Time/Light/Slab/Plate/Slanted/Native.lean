module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Slanted.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Slanted.Bound.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Transverse.Site
import Mathlib.Tactic.Ring

/-! # The forward copy is a horizontal time insertion after shearing -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate

open Matrix
open Chess (openPath)
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator

open UniqueCFT.Entropy
open Slab.Tilt (Layer rot rowShift shear halfMap drift drifting)
open Angular (cellIndex)
namespace Slanted


variable {n : ℕ} {T b : ℕ+} {h R i k : ℕ} {τ : ℤ} (E : Slanted n)

private theorem native_column (ha : E.Aligned τ T h i k)
    (hr : 2 ≤ R) (hw : |E.lag| ≤ 2*(R:ℤ))
    (x : FullPath n T b) {j : ℤ} (hj : 0 ≤ j) (hj' : j ≤ 1)
    {z : Sweep.Site} (hz : 8*(R:ℤ) ≤ E.pose.atSite z 0 ∧ E.pose.atSite z 0 ≤ (h:ℤ)-8*R) :
    E.column T b h τ (Tilt.native n T b h i (shear n T (wide T) b x)) j z =
    frame x (ordinaryStart τ h R k) (6*R) (cellIndex (6*R) (E.forwardCut R+j))
      ((E.forwardPose T h R k).reduce (wide T) b z) := by
  obtain ⟨hw₁,hw₂⟩ := abs_le.mp hw
  have hd : 0 ≤ E.forwardCut R+j := by unfold forwardCut; omega
  have hd' : E.forwardCut R+j ≤ (↑(6*R:ℕ):ℤ) := by unfold forwardCut; omega
  have hcell : ((cellIndex h (E.pose.atSite z 0+j)).val : ℤ) = E.pose.atSite z 0+j :=
    cell_cast (by omega) (by omega)
  have hs : ↑(2*i*h + (cellIndex h (E.pose.atSite z 0+j)).val : ℕ) =
      2*(i:ℤ)*h + (E.pose.atSite z 0+j) := by
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,hcell]
  unfold column Tilt.native
  erw [shear_rot,Pose.reduce_apply,frame_apply _ _ hd hd']
  apply congrArg₂ x
  · rw [add_right_comm (E.center T τ) j,Int.cast_add,ha.time]
    unfold ordinaryStart forwardCut
    push_cast
    ring
  apply Prod.ext
  · change (↑(2*i*h + (cellIndex h (E.pose.atSite z 0+j)).val:ℕ) : ZMod (wide T).val) =
      ((E.forwardPose T h R k).atSite z 0 : ZMod (wide T).val) +
        ((E.forwardCut R+j:ℤ) : ZMod (wide T).val)
    rw [← Int.cast_natCast,hs,Int.cast_add,ha.space]
    simp only [forwardPose,Pose.atSite_move,Pi.add_apply,Pi.single_eq_same,forwardCut]
    push_cast
    ring
  · simp [forwardPose,Pose.atSite_move]

theorem native_observe (ha : E.Aligned τ T h i k)
    (hr : 2 ≤ R) (hw : |E.lag| ≤ 2*(R:ℤ))
    (hz : ∀ z ∈ E.probe.region, 8*(R:ℤ) ≤ E.pose.atSite z 0 ∧ E.pose.atSite z 0 ≤ (h:ℤ)-8*R)
    (x : FullPath n T b) :
    E.observe T b h τ (Tilt.native n T b h i (shear n T (wide T) b x)) =
      E.forward T h R k (frame x (ordinaryStart τ h R k) (6*R)) := by
  have he (j : ℤ) (h₁ : 0 ≤ j) (h₂ : j ≤ 1) (z) (h : z ∈ E.probe.region) :=
    E.native_column ha hr hw x h₁ h₂ (hz z h)
  have h₀ := he 0 le_rfl zero_le_one
  simp only [add_zero] at h₀
  have h₁ := he 1 zero_le_one le_rfl
  unfold observe forward
  dsimp only
  split
  · exact E.probe.read_congr h₁ fun z h => h₀ z (E.probe.sites_subset_region h)
  · exact E.probe.read_congr h₀ fun z h => h₁ z (E.probe.sites_subset_region h)

end Slanted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate
end
