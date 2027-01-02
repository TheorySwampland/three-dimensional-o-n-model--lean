module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Input
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The full working cylinder fits inside a magnetic observation box at twice its spatial depth. Both signs of the displaced reference retain room for a disjoint annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Outward

open Critical Reference TreeJet Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Survey (extentBox thickness)
open Relay.Layout (domain size)
open scoped Classical

structure Place (m c j d : ℕ) (p : Site) : Prop where
  multiplier : 1 ≤ c
  base : 1 < width m
  large : 25*width m ≤ j
  room : 16*(width m*(32*thickness 4 (2*c*j))) ≤ d
  upper : d ≤ width m * width m^j
  nearby : ‖p‖ ≤ (((1+10*width m)*width m^j:ℕ):ℝ)

namespace Place

variable {m c j d : ℕ} {p : Site} (a : Place m c j d p)

local notation "Z" => box (extentBox m (2*c*j))
local notation "S" => domain m (c*j)
local notation "D" => TreeJet.Layout.outer m (2*c*j) (d/16) p

include a

theorem large_ratio : j ≤ c*j := Nat.le_mul_of_pos_left _ a.multiplier

theorem large_box : j+1 ≤ 2*c*j := by
  have := a.large_ratio
  have := a.large
  have := a.base
  rw [mul_assoc]
  omega

theorem initial : Relay.Positive.Distance m j d := by
  have hj : 1 ≤ j := by have := a.large; have := a.base; omega
  have h := (Nat.le_succ j).trans a.large_box
  refine ⟨a.base,a.large,le_trans ?_ a.room,a.upper⟩
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (by rw [thickness,thickness,max_eq_right hj,max_eq_right (hj.trans h)]
        exact Nat.pow_le_pow_left h _)))

theorem depth : j ≤ d := by
  have hj : j ≤ thickness 4 j := (le_max_right 1 j).trans (Nat.le_self_pow (by decide) _)
  exact hj.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 32)).trans
    ((Nat.le_mul_of_pos_left _ (width_pos m)).trans
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 16)).trans a.initial.room)))

theorem wide : Relay.Positive.Distance m (2*c*j) d := by
  have h := (Nat.le_succ j).trans a.large_box
  exact ⟨a.base,a.large.trans h,a.room,a.upper.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (width_pos _) h))⟩

theorem position : Expense.Position m (2*c*j) (d/16) p := by
  refine ⟨a.wide.fits,a.wide.first.upper,a.nearby.trans (Nat.cast_le.mpr ?_),a.wide.large⟩
  rw [TreeJet.Layout.smallBox]
  refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (width_pos _) a.large_box))
  rw [pow_succ',← mul_assoc]
  refine Nat.mul_le_mul_right _ ?_
  have h : 2 ≤ width m := a.base
  exact le_trans (by omega : 1+10*width m ≤ (1+9*width m)*2) (Nat.mul_le_mul_left _ h)

theorem domain_subset : S ⊆ Z := by
  apply Critical.Cut.box_subset
  rw [size,extentBox,mul_assoc 2,two_mul,pow_add]
  have h : c*j ≤ width m^(c*j) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left a.base _)
  exact (Nat.mul_le_mul_right _ h).trans (Nat.le_mul_of_pos_left _ (by omega))

theorem exterior : D ⊆ S := by
  intro y hy
  have hp := a.wide.fits.limit hy
  have hd := Nat.cast_le (α := ℝ) |>.mpr ((Nat.div_le_self d 16).trans a.upper)
  refine mem_box_norm.mpr ((norm_le_norm_sub_add y p).trans
    ((add_le_add (hp.trans ((half_le_self (Nat.cast_nonneg _)).trans hd)) a.nearby).trans ?_))
  rw [← Nat.cast_add]
  apply Nat.cast_le.mpr
  rw [← Nat.add_mul,size]
  have hb : width m + (1+10*width m) ≤ c*j := by
    have := a.large
    have := a.large_ratio
    have := a.base
    omega
  exact Nat.mul_le_mul hb (Nat.pow_le_pow_right (width_pos _) a.large_ratio)

theorem center : p ∈ D := by
  have hp := a.wide.fits.within (p := p) (x := p) (by rw [sub_self,norm_zero]; positivity)
  unfold TreeJet.Layout.inner at hp
  unfold TreeJet.Layout.outer
  exact Finset.map_subset_map.mpr (Critical.Cut.box_subset
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.div_le_self ..)) _)) hp

theorem point : p ∈ S := a.exterior a.center

variable {A : Type} [Fintype A] {K : Channel (width m) A}

theorem single (hc : Meet.Mixing.Interior K) :
    Entry.Single K (2*c*j) (Entry.cost 1 (2*c*j)) S ↑D
      (TreeJet.Layout.report m (2*c*j) (d/16) p) := by
  have hp := a.position.packet hc
  exact ⟨hp.depth,hp.card,fun y hy => a.exterior (hp.localize hy),hp.localize⟩

end Place

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Outward
end
