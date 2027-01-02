module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.District
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A charge box can meet at most one of the terminal districts. All other private reports keep their original exterior supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture

open Critical Finset Reference
open Survey (Index thickness district)
open Stress.Fixed.Construction.Mesh.Root.Block (width mem_move_box)
open scoped Classical

variable {A : Type} [Fintype A] {m g j : ℕ} {K : Channel (width m) A}
    {w : List Signal.Mark} {c : Site} {i b : Index w}

def distant (g : ℕ) (c : Site) (p : Signal.Mark) :=
  3 * (p.2.1:ℝ) ≤ g * ‖c - p.1‖

theorem others_distant (hs : Survey.Spaced g w) (hi : ¬ distant g c (w.get i))
    (hb : b ≠ i) : distant g c (w.get b) := by
  have he := mul_le_mul_of_nonneg_left
    (norm_sub_le_norm_sub_add_norm_sub (w.get i).1 c (w.get b).1)
    (Nat.cast_nonneg (α := ℝ) g)
  rw [norm_sub_rev _ c,mul_add] at he
  unfold distant at *
  linarith only [he,hi,hs i b hb.symm,Nat.cast_nonneg (α := ℝ) (w.get i).2.1,
    Nat.cast_nonneg (α := ℝ) (w.get b).2.1]

variable (h : Expense.Record K g j w)
include h

theorem small_charge (i : Index w) : (g:ℝ)*(j^2:ℕ) < (w.get i).2.1 := by
  have hj := h.large'
  have hh : j^2 < thickness 4 j := by
    rw [thickness,max_eq_right (by omega)]
    exact Nat.pow_lt_pow_right hj (by decide)
  have hp := Nat.mul_lt_mul_of_pos_left hh h.positive
  exact_mod_cast hp.trans_le ((Nat.le_mul_of_pos_left _ (show 0 < width m by
    have := h.base; omega)).trans (h.parcel.gaps.2.2.2 i).1)

theorem distant_disjoint (hd : distant g c (w.get i)) :
    Disjoint (StatisticalMechanics.move c (box (j^2))) (district m g (thickness 4 j) (w.get i) (thickness 4 j)) := by
  refine disjoint_left.mpr fun z hz ht => ?_
  have hu := Survey.district_distance h.base h.positive h.parcel.gaps.2.1
    (h.parcel.gaps.2.2.2 i).1 ht
  have he := mul_le_mul_of_nonneg_left
    (norm_sub_le_norm_sub_add_norm_sub c z (w.get i).1)
    (Nat.cast_nonneg (α := ℝ) g)
  rw [norm_sub_rev c z,mul_add] at he
  have hh := mul_le_mul_of_nonneg_left ((mem_move_box ..).mp hz) (Nat.cast_nonneg (α := ℝ) g)
  unfold distant at hd
  linarith only [he,hh,hu,hd,small_charge h i]

theorem gate_disjoint (hb : b ≠ i) :
    let Y := Survey.shell m g (thickness 4 j) (w.get b)
    Disjoint (Meet.Erase.inputs K Y.2 Y.1)
      (district m g (thickness 4 j) (w.get i) (thickness 4 j)) :=
  disjoint_left.mpr fun _ hv =>
    Survey.inputs_apart h.base h.positive h.parcel.gaps.2.1
      (fun t => (h.parcel.gaps.2.2.2 t).1) h.parcel.gaps.2.2.1 h.interior hb hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture
end
