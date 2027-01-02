module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Belt.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Enclosure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Place all the directed holes in a single lattice box. Disjointness is required within each reading only. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Belt

open Critical Finset
open Stress.Fixed.Construction.Mesh.Root.Block (mem_move_box)
open Survey (Index)
open scoped Classical

variable {δ R : ℝ} {d : ℕ} {x z : Site} {p : List Signal.Mark}

structure Placed (p : List Signal.Mark) (δ R : ℝ) : Prop where
  inside : front p δ ⊆ box ⌊R⌋₊
  disjoint : ∀ i a : Index p, i ≠ a → Disjoint (disk (p.get i) δ) (disk (p.get a) δ)
  axial : ∀ i : Index p, paired (p.get i).2.1 δ ⊆ box ⌊R⌋₊
  separate : ∀ i : Index p, Disjoint (offsets (p.get i).2.1 δ)
    (StatisticalMechanics.move (Survey.axis (p.get i).2.1) (offsets (p.get i).2.1 δ))

theorem house (hδ : 0 ≤ δ) (hh : δ ≤ 1) (hR : 0 ≤ R)
    (h : ‖z‖ + d ≤ R) : StatisticalMechanics.move z (offsets d δ) ⊆ box ⌊R⌋₊ := by
  intro c hc
  rw [offsets,mem_move_box,← mem_box_norm] at hc
  have he := ((mem_offsets (d := d) hδ).mp hc).trans
    (mul_le_of_le_one_right (Nat.cast_nonneg _) hh)
  refine (mem_floor hR).mpr ((norm_le_norm_sub_add c z).trans ?_)
  rw [add_comm]
  exact (add_le_add le_rfl he).trans h

theorem place {g : ℕ} (h : Survey.Spaced g p)
    (hd : ∀ i : Index p, 0 < (p.get i).2.1)
    (hg : (g:ℝ)*δ ≤ 1) (hδ : 0 ≤ δ) (hh : δ ≤ 1/4) (hR : 0 ≤ R)
    (hc : ∀ i : Index p, ‖(p.get i).1‖ + (p.get i).2.1 ≤ R ∧
      ‖Survey.axis (p.get i).2.1‖ + (p.get i).2.1 ≤ R) :
    Placed p δ R := by
  have hu : δ ≤ 1 := hh.trans (by norm_num)
  refine ⟨?_,fun _ _ hij => distinct hg hδ h hij,?_,fun i => twin (hd i) hδ hh⟩
  · intro c hv
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
    exact house hδ hu hR (hc i).1 hi
  intro i
  refine union_subset ?_ (house hδ hu hR (hc i).2)
  intro c hv
  refine (mem_floor hR).mpr (((mem_offsets hδ).mp hv).trans ?_)
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) hu).trans
    ((le_add_of_nonneg_left (norm_nonneg _)).trans (hc i).2)

open Network Reference
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready)
open Contact (Words)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)

variable {A κ : Type} [Fintype A] {m g j : ℕ} {K : Channel (width m) A}
    {F : Flow.Frame κ} {b : Book κ} {t : F.Tone} {u : Words t} {ε : ℝ}

theorem place_ready (hτ : b.unit.val ≤ 1) (hu : Ready ε t j u)
    (hr : Expense.Record K g j (Contact.marks b t j u))
    (hg : (g:ℝ)*δ ≤ 1) (hδ : 0 ≤ δ) (hh : δ ≤ 1/4)
    (hR : (2+11*F.period)*F.period^j ≤ R) :
    Placed (Contact.marks b t j u) δ R := by
  have hp := F.period_pos
  refine place hr.parcel.gaps.2.2.1 ?_ hg hδ hh (le_trans (by positivity) hR)
    (fun i => ⟨(enclose hτ hu i).1.trans hR,(enclose hτ hu i).2.trans hR⟩)
  intro i
  exact (Nat.mul_pos (width_pos m) (Nat.mul_pos hr.positive hr.parcel.gaps.2.1)).trans_le
    (hr.parcel.gaps.2.2.2 i).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Belt
end
