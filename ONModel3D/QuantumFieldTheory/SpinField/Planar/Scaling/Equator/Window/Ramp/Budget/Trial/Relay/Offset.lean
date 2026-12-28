module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Spin
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! An integer trial cube with uniform mass and deterministic clearance.
The side length is twice the integer part of one sixteenth of the radius,
plus the central site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay

open StatisticalMechanics PhaseDiagram
open Prediction (gap gap_le gap_triangle gap_self gap_symm)

def pivot (o : Site) (l : ℕ) : Site := o + Pi.single 0 ((l / 2 : ℕ) : ℤ)

def offset (o : Site) (l : ℕ) : Finset Site :=
  move (pivot o l) (box (l / 16))

theorem gap_pivot (o : Site) (l : ℕ) : gap o (pivot o l) = l / 2 := by
  have h : (gap o (pivot o l) : ℝ) = ((l / 2 : ℕ) : ℝ) := by
    rw [Prediction.gap_cast, dist_eq_norm, pivot, add_sub_cancel_left, Pi.norm_single,
      Int.norm_natCast]
  exact_mod_cast h

theorem offset_subset (o : Site) (l : ℕ) : offset o l ⊆ move o (box l) :=
  Prediction.move_inside (by rw [gap_pivot]; omega)

theorem offset_nonempty (o : Site) (l : ℕ) : (offset o l).Nonempty :=
  ⟨pivot o l, gap_le.mp ((gap_self _).le.trans (Nat.zero_le _))⟩

theorem offset_card_eq (o : Site) (l : ℕ) : (offset o l).card = (2 * (l / 16) + 1) ^ 3 := by
  rw [offset, move, Finset.card_map, Pressure.box_card]

theorem offset_card (o : Site) (l : ℕ) : l ^ 3 ≤ 4096 * (offset o l).card := by
  rw [offset_card_eq, show (4096 : ℕ) = 16 ^ 3 by norm_num, ← mul_pow]
  exact Nat.pow_le_pow_left (by omega) _

theorem offset_card_real (o : Site) (l : ℕ) :
    (l : ℝ) ^ 3 ≤ 4096 * ((offset o l).card : ℝ) := by
  exact_mod_cast offset_card o l

variable {o x y : Site} {l s : ℕ}

theorem offset_gap (hl : 2 ≤ l) (hx : x ∈ offset o l) :
    l ≤ 4 * gap o x ∧ 8 * gap o x ≤ 5 * l := by
  have ha := gap_le.mpr (show x ∈ move (pivot o l) (box (l / 16)) from hx)
  have hb := gap_triangle o x (pivot o l)
  have hc := gap_triangle o (pivot o l) x
  rw [gap_pivot, gap_symm x] at hb
  rw [gap_pivot] at hc
  omega

theorem offset_outside (hl : 2 ≤ l) (hs : 4 * s < l) :
    Disjoint (offset o l) (move o (box s)) := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  have := (offset_gap hl hx).1
  have := gap_le.mpr hy
  omega

theorem offset_diameter (hx : x ∈ offset o l) (hy : y ∈ offset o l) :
    8 * gap x y ≤ l := by
  have ha := gap_le.mpr (show x ∈ move (pivot o l) (box (l / 16)) from hx)
  have hb := gap_le.mpr (show y ∈ move (pivot o l) (box (l / 16)) from hy)
  have hc := gap_triangle x (pivot o l) y
  rw [gap_symm x (pivot o l)] at hc
  omega

theorem offset_sub (hx : x ∈ offset o l) (hy : y ∈ offset o l) : y - x ∈ box l := by
  apply NonGaussian.Charge.Tail.radius_le.mp
  change gap x y ≤ l
  have := offset_diameter hx hy
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay
end
