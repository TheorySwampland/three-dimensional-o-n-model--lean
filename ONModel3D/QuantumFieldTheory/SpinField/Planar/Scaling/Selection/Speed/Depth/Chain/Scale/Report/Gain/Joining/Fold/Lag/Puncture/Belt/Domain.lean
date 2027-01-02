module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Round
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Keep the same directed lattice offsets at the mark and at the two ends of its reference. Only the magnetic term uses the union of all marked holes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Belt

open Critical Finset
open Stress.Fixed.Construction.Mesh.Root.Block (mem_move_box)
open Survey (Index)
open scoped Classical

variable {δ R : ℝ} {d : ℕ} {x z : Site} {p : List Signal.Mark}

def offsets (d : ℕ) (δ : ℝ) := box ⌊(d:ℝ)*δ⌋₊

def disk (a : Signal.Mark) (δ : ℝ) := StatisticalMechanics.move a.1 (offsets a.2.1 δ)

def front (p : List Signal.Mark) (δ : ℝ) :=
  univ.biUnion fun i : Index p => disk (p.get i) δ

def paired (d : ℕ) (δ : ℝ) := offsets d δ ∪ StatisticalMechanics.move (Survey.axis d) (offsets d δ)

def main (p : List Signal.Mark) (δ R : ℝ) := box ⌊R⌋₊ \ front p δ

def side (d : ℕ) (δ R : ℝ) := box ⌊R⌋₊ \ paired d δ

theorem mem_floor (hR : 0 ≤ R) : x ∈ box ⌊R⌋₊ ↔ ‖x‖ ≤ R := by
  rw [mem_box_norm,pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _),
    pi_norm_le_iff_of_nonneg hR]
  refine forall_congr' fun i => ?_
  rw [Int.norm_eq_abs,← Int.cast_abs,← Nat.cast_natAbs,Nat.cast_le,Nat.le_floor_iff hR]

theorem mem_offsets (hδ : 0 ≤ δ) : x ∈ offsets d δ ↔ ‖x‖ ≤ d*δ :=
  mem_floor (by positivity)

theorem mem_disk (hδ : 0 ≤ δ) {a : Signal.Mark} :
    x ∈ disk a δ ↔ ‖x-a.1‖ ≤ a.2.1*δ := by
  rw [disk,offsets,mem_move_box,← mem_box_norm]
  exact mem_offsets hδ

theorem mem_pair (hδ : 0 ≤ δ) :
    x ∈ paired d δ ↔ ‖x‖ ≤ d*δ ∨ ‖x-Survey.axis d‖ ≤ d*δ := by
  rw [paired,mem_union,mem_offsets hδ,offsets,mem_move_box,← mem_box_norm]
  exact or_congr Iff.rfl (mem_offsets hδ)

theorem mem_main (hδ : 0 ≤ δ) (hR : 0 ≤ R) :
    x ∈ main p δ R ↔ ‖x‖ ≤ R ∧
      ∀ i : Index p, (p.get i).2.1*δ < ‖x-(p.get i).1‖ := by
  simp only [main,front,mem_sdiff,mem_floor hR,mem_biUnion,mem_univ,true_and,
    mem_disk hδ,not_exists,not_le]

theorem mem_side (hδ : 0 ≤ δ) (hR : 0 ≤ R) :
    x ∈ side d δ R ↔ ‖x‖ ≤ R ∧ d*δ < ‖x‖ ∧ d*δ < ‖x-Survey.axis d‖ := by
  rw [side,mem_sdiff,mem_floor hR,mem_pair hδ,not_or,not_le,not_le]

theorem distinct {g : ℕ} (hg : (g:ℝ)*δ ≤ 1) (hδ : 0 ≤ δ) (h : Survey.Spaced g p)
    {i a : Index p} (hi : i ≠ a) : Disjoint (disk (p.get i) δ) (disk (p.get a) δ) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  have hx' := (mem_disk hδ).mp hx
  rw [norm_sub_rev] at hx'
  have hh := (norm_sub_le_norm_sub_add_norm_sub (p.get i).1 x (p.get a).1).trans
    (add_le_add hx' ((mem_disk hδ).mp hy))
  have h₁ := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) g)
  have h₂ := mul_le_mul_of_nonneg_right hg (show 0 ≤
    ((p.get i).2.1:ℝ)+(p.get a).2.1 by positivity)
  linarith only [h₁,h₂,h i a hi,Nat.cast_nonneg (α := ℝ) (p.get i).2.1,
    Nat.cast_nonneg (α := ℝ) (p.get a).2.1]

theorem twin (hd : 0 < d) (hδ : 0 ≤ δ) (hh : δ ≤ 1/4) :
    Disjoint (offsets d δ) (StatisticalMechanics.move (Survey.axis d) (offsets d δ)) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  have ha := (mem_offsets hδ).mp hx
  rw [offsets,mem_move_box,← mem_box_norm] at hy
  have hb := (mem_offsets (d := d) hδ).mp hy
  rw [norm_sub_rev] at hb
  have hc := (norm_le_norm_sub_add (Survey.axis d) x).trans (add_le_add hb ha)
  rw [Magnet.norm_axis] at hc
  have hp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  linarith only [hc,hp,mul_le_mul_of_nonneg_left hh hp.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Belt
end
