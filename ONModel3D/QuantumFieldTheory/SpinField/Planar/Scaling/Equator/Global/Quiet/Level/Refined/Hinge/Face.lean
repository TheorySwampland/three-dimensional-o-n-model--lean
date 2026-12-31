module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Hinge.Hub
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Hinge.Sweep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Represent all four regions at the hinge by two outer caps and the optional central cap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Hinge

open Set Metric Real Filter
open Bow (Readout)
open Bow.Fan
open Latitude (belt widths)
open Congruence (Aim)
open scoped Topology

variable {θ d r s C : ℝ}

open Biarc
open Tip (altitude east)
open scoped RealInnerProductSpace Pointwise

variable {a b m t w l e : ℝ} {x y : Space}

structure Face (θ d a b : ℝ) (Z : ℝ → Set ℂ) : Prop where
  lhs : |a| ≤ d
  rhs : |b| ≤ d
  mem : ∀ r ∈ widths, ∀ z, z ∈ Terminal.view θ r (Z r) ↔
    cos r < altitude a 0 (stereo z) ∨ cos r < altitude b 0 (stereo z) ∨
      (a = -d ∧ b = d ∧ cos r < stereo z 0)

private theorem neg_angle (d : ℝ) (x : Space) : altitude d π x = altitude (-d) 0 x := by
  simp only [altitude,east,sin_pi,cos_pi,sin_zero,cos_zero,cos_neg,sin_neg]
  ring

theorem zero_angle (x : Space) : altitude 0 0 x = x 0 := by simp [altitude]

theorem arm_view (ht : θ ∈ belt) (hr : r ∈ widths) (d u : ℝ) (z : ℂ) :
    z ∈ Terminal.view θ r (Bow.arm (θ,r) d u) ↔
      cos r < altitude d u (stereo z) ∨ cos r < stereo z 0 := by
  rw [Bow.arm,Terminal.view,smul_set_union,mem_union]
  exact (altitude_view ht hr d u z).or ((altitude_view ht hr 0 0 z).trans
    (by rw [zero_angle]))

def lhs (θ d r : ℝ) := Bow.arm (θ,r) d π
def rhs (θ d r : ℝ) := Bow.arm (θ,r) d 0

theorem left_face (ht : θ ∈ belt) (hd : 0 < d) : Face θ d (-d) 0 (lhs θ d) := by
  refine ⟨by rw [abs_neg,abs_of_pos hd],by rw [abs_zero]; exact hd.le,?_⟩
  intro r hr z
  rw [lhs,arm_view ht hr,neg_angle,zero_angle]
  tauto

theorem right_face (ht : θ ∈ belt) (hd : 0 < d) : Face θ d d 0 (rhs θ d) := by
  refine ⟨by rw [abs_of_pos hd],by rw [abs_zero]; exact hd.le,?_⟩
  intro r hr z
  rw [rhs,arm_view ht hr,zero_angle]
  tauto

theorem both_face (ht : θ ∈ belt) (hd : d ∈ Ioc (0:ℝ) (1/1000)) :
    Face θ d 0 0 (fun r => lhs θ d r ∩ rhs θ d r) := by
  have hv : |(0:ℝ)| ≤ d := by rw [abs_zero]; exact hd.1.le
  refine ⟨hv,hv,?_⟩
  intro r hr z
  rw [lhs,rhs,Bow.overlap (show (θ,r) ∈ Loop.patch from ⟨ht,hr⟩)
    (show d ∈ Icc 0 (1/100) from ⟨hd.1.le,hd.2.trans (by norm_num)⟩),
    altitude_view ht hr,zero_angle]
  tauto

theorem either_face (ht : θ ∈ belt) (hd : 0 < d) :
    Face θ d (-d) d (fun r => lhs θ d r ∪ rhs θ d r) := by
  refine ⟨by rw [abs_neg,abs_of_pos hd],by rw [abs_of_pos hd],?_⟩
  intro r hr z
  have he : Terminal.view θ r (lhs θ d r ∪ rhs θ d r) =
      Terminal.view θ r (lhs θ d r) ∪ Terminal.view θ r (rhs θ d r) :=
    smul_set_union ..
  rw [he,mem_union,lhs,rhs,arm_view ht hr,arm_view ht hr,neg_angle]
  tauto

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Hinge
end
