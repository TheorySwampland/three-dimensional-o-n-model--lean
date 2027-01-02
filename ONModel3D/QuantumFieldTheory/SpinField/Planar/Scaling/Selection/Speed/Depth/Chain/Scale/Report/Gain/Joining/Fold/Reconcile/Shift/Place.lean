module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Shift.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Annulus.Margin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Move a child site inside a fixed safety margin. Its reference distances and both calibration prices stay unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Shift

open Critical Reference TreeJet Real
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open TreeJet.Layout (diameter smallBox)
open Relay.Positive (Distance inner)
open Survey (thickness)

variable {m j n₀ d n : ℕ} {ρ : Spacing} {u v : Signal.Mark}

/-- Requirements for one calibrated child and the integer quotient of its reference distance. -/
structure Place (m j n₀ : ℕ) (ρ : Spacing) (u : Signal.Mark) : Prop where
  room : Layout.Room m j (diameter ρ u)
  space : ‖u.1‖ + (u.2.1:ℝ) + 2*(width m:ℝ) ≤ smallBox m j
  child : Distance m j u.2.1
  fine : n₀ ≤ u.2.1
  parent : Distance m (j-1) (u.2.1 / width m)
  raised : n₀ ≤ u.2.1 / width m
  wide : 4*diameter ρ u ≤ u.2.1
  scale : exp (Real.log (width m)/2*j) ≤ diameter ρ u

theorem Place.position (h : Place m j n₀ ρ u) : Expense.Position m j (diameter ρ u) u.1 := by
  have h₀ := h.wide
  exact ⟨h.room,(by omega : diameter ρ u ≤ u.2.1).trans h.child.upper,
    le_trans (by linarith only [Nat.cast_nonneg (α := ℝ) u.2.1,
      Nat.cast_nonneg (α := ℝ) (width m)]) h.space,h.child.large⟩

theorem room_length (h : Layout.Room m j d) :
    j ≤ d ∧ 32*width m ≤ d := by
  have hp := Layout.Room.positive j
  have h₁ : j ≤ thickness 4 j :=
    (le_max_right ..).trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)
  refine ⟨h₁.trans (le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 32))
    ((Nat.le_mul_of_pos_left _ (width_pos m)).trans h.fits)),?_⟩
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right 32 hp)).trans h.fits

theorem inner_distance (hρ : (width m:ℝ)*ρ.val ≤ 1) (u : Signal.Mark) :
    (64*diameter (inner ρ) u)*width m ≤ u.2.1 := by
  have h := Layout.diameter_le (inner ρ) u
  have h₁ := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 64)
  have h₂ := mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) (width m))
  refine Nat.cast_le (α := ℝ) |>.mp ?_
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  refine h₂.trans ?_
  change 64*(ρ.val/64 * (u.2.1:ℝ)) * width m ≤ _
  exact (le_of_eq (by ring)).trans
    ((mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg (α := ℝ) u.2.1)).trans_eq (one_mul _))

theorem shift_place (hρ : (width m:ℝ)*ρ.val ≤ 1)
    (hj : 25*width m+1 ≤ j) (hn : n₀ ≤ j)
    (hp : Layout.Placed m 1 j (diameter (inner ρ) u) u.1)
    (hu : u.2.1 ≤ width m * width m^j)
    (hs : ‖u.1‖ + (u.2.1:ℝ) + 6*(width m:ℝ) ≤ smallBox m j)
    (hv : Close m u v) :
    Place m j n₀ (inner ρ) v := by
  have he : u.2.1 = v.2.1 := congrArg Prod.fst hv.1
  have hd : diameter (inner ρ) u = diameter (inner ρ) v :=
    congrArg (fun a : ℕ => ⌊(inner ρ).val * a⌋₊) he
  have hh : Layout.Room m j (diameter (inner ρ) v) := by
    rw [← hd]
    simpa only [pow_one] using hp.room
  rw [he] at hu hs
  have h₀ : 64*diameter (inner ρ) v ≤ v.2.1 / width m :=
    (Nat.le_div_iff_mul_le (width_pos m)).mpr (inner_distance hρ v)
  have h₁ : v.2.1 / width m ≤ v.2.1 := Nat.div_le_self ..
  have h₂ := (room_length hh).1
  have h₃ := hh.fits
  have h₄ : v.2.1 / width m ≤ width m * width m^(j-1) := by
    apply Nat.le_of_mul_le_mul_left _ (width_pos m)
    refine (Nat.mul_div_le _ _).trans (hu.trans_eq ?_)
    have hw : width m^j = width m * width m^(j-1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ j)]
      rw [pow_succ']
    rw [hw]
  have h₅ : width m*(32*thickness 4 (j-1)) ≤ diameter (inner ρ) v :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (max_le_max le_rfl (Nat.sub_le j 1)) 4))).trans h₃
  refine ⟨hh,?_,⟨hh.base,by omega,by omega,hu⟩,by omega,
    ⟨hh.base,by omega,by omega,h₄⟩,by omega,by omega,?_⟩
  · have h := (norm_le_norm_sub_add v.1 u.1).trans (add_le_add hv.symm.2 le_rfl)
    linarith only [h,hs]
  rw [← hd]
  exact Exchange.floored hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Shift
end
