module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.WindowCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For the shorter arms only two disjoint calibration rings are
needed. The third-root cutoff for a full ordinary word disappears. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive

open Critical Filter Finset Real Reference TreeJet WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Survey (extentBox thickness axis)
open Expense (Position StateSpace)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg_pos)
open scoped Classical Topology

variable {m j n : ℕ} {ν : State} {α H : ℝ}

structure Distance (m j n : ℕ) : Prop where
  base : 1 < width m
  large : 25*width m ≤ j
  room : 16*(width m * (32*thickness 4 j)) ≤ n
  upper : n ≤ width m * width m^j

namespace Distance

variable (a : Distance m j n)

include a

theorem fits : TreeJet.Layout.Room m j (n/16) :=
  ⟨a.base,(Nat.le_div_iff_mul_le (by decide : 0 < 16)).mpr ((mul_comm ..).trans_le a.room)⟩

theorem positive : 0 < n/16 := by have := a.fits.minimum; omega

theorem first : Position m j (n/16) 0 :=
  ⟨a.fits,(Nat.div_le_self ..).trans a.upper,by rw [norm_zero]; positivity,a.large⟩

theorem last : Position m j (n/16) (axis n) := by
  refine ⟨a.fits,a.first.upper,?_,a.large⟩
  rw [Magnet.norm_axis]
  exact Nat.cast_le.mpr (a.upper.trans (Nat.mul_le_mul_right _ (by omega)))

theorem separate :
    Disjoint (TreeJet.Layout.outer m j (n/16) 0 : Set Site)
      (TreeJet.Layout.outer m j (n/16) (axis n) : Set Site) := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  have he := (norm_le_norm_sub_add (axis n) x).trans
    (add_le_add (by rw [norm_sub_rev]; exact a.fits.limit hy :
      ‖axis n-x‖ ≤ ((n/16:ℕ):ℝ)/2) (by simpa only [sub_zero] using a.fits.limit hx :
      ‖x‖ ≤ ((n/16:ℕ):ℝ)/2))
  rw [Magnet.norm_axis] at he
  have hd : n ≤ n/16 := Nat.cast_le.mp (by linarith only [he] : (n:ℝ) ≤ ((n/16:ℕ):ℝ))
  have := a.positive
  omega

theorem compare {L : ℕ} {M Z : ℝ} (v : Expense.Price ν m α)
    (hM : 1 ≤ M) (he : v.C*Expense.Record.factor m 1*M ≤ Z)
    (hs : Equator.Window.Ramp.Budget.Plan.Scale.leg ν (n*width L) ≤ M*H*
      Equator.Window.Ramp.Budget.Plan.Scale.leg ν L) :
    Equator.Window.Ramp.Budget.Plan.Scale.leg ν (n/16*width L) ≤ Z*H*
      Equator.Window.Ramp.Budget.Plan.Scale.leg ν L := by
  have hd := a.positive
  have h₀ : 1 ≤ n/16*width L := Nat.mul_pos hd (width_pos L)
  have h₁ := Nat.mul_le_mul_right (width L) (Nat.div_le_self n 16)
  have h₂ : ((n*width L:ℕ):ℝ) ≤ Expense.Record.factor m 1*((n/16*width L:ℕ):ℝ) := by
    rw [Nat.cast_mul,Nat.cast_mul,← mul_assoc]
    have hv : 32 ≤ Expense.Record.factor m 1 := by
      rw [Expense.Record.factor,Nat.cast_one]
      linarith only [Nat.one_le_cast (α := ℝ) |>.mpr (width_pos m)]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ) |>.mpr (show n ≤ 32*(n/16) by omega)).trans
      ((Nat.cast_mul ..).le.trans (mul_le_mul_of_nonneg_right
        ((show ((32:ℕ):ℝ) = 32 by norm_num).le.trans hv) (Nat.cast_nonneg _)))) (Nat.cast_nonneg _)
  have hc := v.growth.constant_pos
  have hH := pos_of_mul_pos_right (pos_of_mul_pos_left
    ((leg_pos v.growth.free _).trans_le hs) (leg_pos v.growth.free L).le)
    (zero_le_one.trans hM)
  refine (Expense.compare v.growth h₀ h₁ h₂).trans ?_
  refine (mul_le_mul_of_nonneg_left hs (by unfold Expense.Record.factor; positivity)).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hH.le)
    (leg_pos v.growth.free _).le

end Distance
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive
