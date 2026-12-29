module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Slanted.Native
import Mathlib.Tactic.Ring

/-! # Reflected insertions lie on opposite transverse cuts -/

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

private theorem reflected_column (ha : E.Aligned τ T h i k)
    (hr : 2 ≤ R) (hw : |E.lag| ≤ 2*(R:ℤ))
    (x : FullPath n T b) {j : ℤ} (hj : 0 ≤ j) (hj' : j ≤ 1)
    {z : Sweep.Site} (hz : 8*(R:ℤ) ≤ E.pose.atSite z 0 ∧ E.pose.atSite z 0 ≤ (h:ℤ)-8*R) :
    E.column T b h τ (Tilt.reflected n T b h i (shear n T (wide T) b x)) j z =
    frame x (transverseStart τ h R k) (h-8*R)
      (cellIndex (h-8*R) ((E.backwardPose h R).atSite z 0))
      (E.backwardCut T h R k + 1 - (j:ZMod (wide T).val),
        ((E.backwardPose h R).atSite z 1 : ZMod b.val)) := by
  obtain ⟨hw₁,hw₂⟩ := abs_le.mp hw
  have hx : (E.backwardPose h R).atSite z 0 = -(E.pose.atSite z 0) + ((h:ℤ)+E.lag-4*R) := by
    simp [backwardPose,Pose.atSite_move,Pose.atSite_mirrorX]
  have hy : (E.backwardPose h R).atSite z 1 = E.pose.atSite z 1 := by
    simp [backwardPose,Pose.atSite_move,Pose.atSite_mirrorX]
  have hd : 0 ≤ (E.backwardPose h R).atSite z 0 := by omega
  have hd' : (E.backwardPose h R).atSite z 0 ≤ ((h-8*R:ℕ):ℤ) := by omega
  let u := cellIndex h (E.pose.atSite z 0+j)
  have hcell : (u.val:ℤ) = E.pose.atSite z 0+j := cell_cast (by omega) (by omega)
  have hu : u.val ≤ 2*(i+1)*h := by
    have hh : h ≤ 2*(i+1)*h := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hs : ((2*(i+1)*h-u.val:ℕ):ℤ) = 2*(i:ℤ)*h + (2*h-(E.pose.atSite z 0+j):ℤ) := by
    rw [Nat.cast_sub hu,hcell]
    push_cast
    ring
  unfold column Tilt.reflected
  erw [shear_rot,frame_apply _ _ hd hd']
  apply congrArg₂ x
  · change (((E.center T τ+j+(((i:ℤ)+1)*h-u.val):ℤ)) : ZMod T.val) = _
    have ha' : E.center T τ+j+(((i:ℤ)+1)*h-u.val) =
        E.center T τ+i*(h:ℤ)+((h:ℤ)-E.pose.atSite z 0) := by
      rw [hcell]
      ring
    rw [ha',Int.cast_add,ha.time,hx]
    unfold transverseStart
    push_cast
    ring
  apply Prod.ext
  · change (((2*(i+1)*h-u.val:ℕ)) : ZMod (wide T).val) =
      E.backwardCut T h R k + 1 - (j:ZMod (wide T).val) +
        ((E.backwardPose h R).atSite z 0 : ZMod (wide T).val)
    rw [← Int.cast_natCast,hs,Int.cast_add,ha.space,hx]
    unfold backwardCut
    push_cast
    ring
  · exact congrArg (fun t : ℤ => (t:ZMod b.val)) hy.symm

theorem reflected_observe (ha : E.Aligned τ T h i k)
    (hr : 2 ≤ R) (hw : |E.lag| ≤ 2*(R:ℤ))
    (hz : ∀ z ∈ E.probe.region, 8*(R:ℤ) ≤ E.pose.atSite z 0 ∧ E.pose.atSite z 0 ≤ (h:ℤ)-8*R)
    (x : FullPath n T b) :
    star (E.observe T b h τ (Tilt.reflected n T b h i (shear n T (wide T) b x))) =
      E.backward T h R k (frame x (transverseStart τ h R k) (h-8*R)) := by
  have he (j : ℤ) (h₁ : 0 ≤ j) (h₂ : j ≤ 1) (z) (h : z ∈ E.probe.region) :=
    E.reflected_column ha hr hw x h₁ h₂ (hz z h)
  have h₀ := he 0 le_rfl zero_le_one
  have h₁ := he 1 zero_le_one le_rfl
  simp only [Int.cast_zero,sub_zero] at h₀
  simp only [Int.cast_one,add_sub_cancel_right] at h₁
  cases hh : E.rev <;> simp [observe,backward,Transverse.value,hh,Probe.read_conjugate]
  all_goals apply congrArg (starRingEnd ℂ)
  · exact E.probe.read_congr h₀ fun z h => h₁ z (E.probe.sites_subset_region h)
  · exact E.probe.read_congr h₁ fun z h => h₀ z (E.probe.sites_subset_region h)

end Slanted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate
end
