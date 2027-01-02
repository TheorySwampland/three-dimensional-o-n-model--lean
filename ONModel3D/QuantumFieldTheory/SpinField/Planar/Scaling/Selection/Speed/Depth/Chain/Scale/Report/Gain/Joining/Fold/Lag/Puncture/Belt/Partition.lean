module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Belt.Geometry
import Mathlib.Tactic.Abel

/-! Exact splitting of a finite signed measurement. References from different marks are independent sums, even when their excluded sites coincide. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Belt

open Critical Finset
open Stress.Fixed.Construction.Mesh.Root.Block (mem_move_box)
open Survey (Index)
open scoped Classical

variable {δ R : ℝ} {d : ℕ} {x z : Site} {p : List Signal.Mark}

variable {A : Type} [AddCommGroup A] {n : ℕ}

theorem translate (f : Site → A) :
    ∑ c ∈ StatisticalMechanics.move z (offsets d δ), f c = ∑ v ∈ offsets d δ, f (z+v) := by
  rw [StatisticalMechanics.move,sum_map]
  rfl

theorem Placed.sum_front (h : Placed p δ R) (f : Site → A) :
    ∑ c ∈ front p δ, f c =
      ∑ i : Index p, ∑ v ∈ offsets (p.get i).2.1 δ, f ((p.get i).1+v) := by
  rw [front,sum_biUnion]
  · exact sum_congr rfl fun _ _ => translate _
  exact fun i _ a _ ha => h.disjoint i a ha

theorem Placed.sum_pair (h : Placed p δ R) (i : Index p) (f : Site → A) :
    ∑ c ∈ paired (p.get i).2.1 δ, f c =
      ∑ v ∈ offsets (p.get i).2.1 δ, (f v + f (Survey.axis (p.get i).2.1 + v)) := by
  rw [paired,sum_union (h.separate i),translate,sum_add_distrib]

def interior (p : List Signal.Mark) (δ R : ℝ) (f : Site → A) (g : Index p → Site → A) :=
  (∑ c ∈ main p δ R, f c) - ∑ i : Index p, ∑ c ∈ side (p.get i).2.1 δ R, g i c

theorem Placed.partition (h : Placed p δ R) (hn : ⌊R⌋₊ ≤ n)
    (f : Site → A) (g : Index p → Site → A) :
    (∑ c ∈ box n, (f c - ∑ i, g i c)) - interior p δ R f g =
      (∑ c ∈ box n \ box ⌊R⌋₊, (f c - ∑ i, g i c)) +
        ∑ i : Index p, ∑ v ∈ offsets (p.get i).2.1 δ,
          (f ((p.get i).1+v) - (g i v + g i (Survey.axis (p.get i).2.1+v))) := by
  have hu (i : Index p) : (∑ c ∈ side (p.get i).2.1 δ R, g i c) =
      (∑ c ∈ box ⌊R⌋₊, g i c) -
        ∑ v ∈ offsets (p.get i).2.1 δ, (g i v + g i (Survey.axis (p.get i).2.1+v)) := by
    rw [side,sum_sdiff_eq_sub (h.axial i),h.sum_pair]
  rw [sum_sdiff_eq_sub (Critical.Cut.box_subset hn),interior,main,
    sum_sdiff_eq_sub h.inside,h.sum_front]
  simp only [hu,sum_sub_distrib]
  rw [sum_comm (s := box ⌊R⌋₊) (t := univ)]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Belt
end
