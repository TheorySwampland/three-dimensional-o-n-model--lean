module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Slide.Shuffle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate.Interior


/-! The smaller panel retains the original boundary mask. Its common inner part agrees exactly even at a partially selected block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Slide

open Finset UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract group le_combine)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open StatisticalMechanics (mem_move)
open Actual.Update
open Actual.Update.Ring
open scoped Classical

local notation "τ" => StatisticalMechanics.move

variable {A X U Z : Type} {m N n s l r a d k : ℕ} {u v : Site}
    {h : τ u (box s) ⊆ box N} {hs : s ≤ N}
    {b : X → Z} {P : Precision}
    {H : Layers A} {R : Finset (Fin (d+1))}

def port (m N s : ℕ) (u : Site) : Finset Site :=
  (full m s).filter fun v => width m • u + v ∈ full m N

def core (m N a : ℕ) (u : Site) : Finset Site :=
  (box (combine a m)).filter fun v => width m • u + v ∈ full m N

theorem core_subset (m N : ℕ) (u : Site) (ha : 0 < a) (hs : 16*a ≤ s) :
    core m N a u ⊆ port m N s u :=
  filter_subset_filter _ (box_subset (Update.Ring.inside m ha hs))

theorem move_core (m N a : ℕ) (u : Site) :
    τ (width m • u) (core m N a u) =
      full m N ∩ τ (width m • u) (box (combine a m)) := by
  ext v
  obtain ⟨w,rfl⟩ : ∃ w, v = width m • u + w := ⟨v-width m • u,(add_sub_cancel _ _).symm⟩
  rw [mem_move,mem_inter,mem_move,core,mem_filter,and_comm]

theorem core_eq (P : Precision) (H : Layers A) (R : Finset (Fin (d+1)))
    (h : τ u (box s) ⊆ box N) (hr : a+r ≤ s)
    (x : Word (Word A m × U) N) :
    Translate.deleted u P H r R (τ (width m • u) (core m N a u)) x =
      masked P H r R (core m N a u) (crop h x) := by
  unfold Translate.deleted masked
  rw [StatisticalMechanics.move,sum_map]
  refine sum_congr rfl fun v hv => ?_
  change (if keep m r R (width m • u+v-width m • u) then
    cellValue P H r (Fibre.fine x) (width m • u+v) else 0) = _
  rw [add_sub_cancel_left,Translate.cell_crop P H h (move_inside (mem_filter.mp hv).1 (combine_add m hr))]

theorem sheet_core (P : Precision) (H : Layers A) (R : Finset (Fin (d+1)))
    (h : τ u (box s) ⊆ box N) (hr : a+r ≤ s) :
    (Translate.sheet u P H r R : Word (Word A m × U) N → ℝ) =
      masked P H r R (core m N a u) ∘ crop h + Translate.outside u P H R r a := by
  funext x
  rw [Pi.add_apply,Function.comp_apply,← core_eq P H R h hr,move_core]
  unfold Translate.sheet Translate.outside Translate.deleted
  rw [sum_inter_add_sum_sdiff]

theorem port_core (P : Precision) (H : Layers A) (R : Finset (Fin (d+1)))
    (u : Site) (N r : ℕ) (ha : 0 < a) (hs : 16*a ≤ s) :
    (masked P H r R (port m N s u) : Word (Word A m × U) s → ℝ) =
      masked P H r R (core m N a u) +
      masked P H r R (port m N s u \ core m N a u) := by
  funext x
  rw [Pi.add_apply]
  unfold masked
  rw [sum_sdiff_eq_sub (core_subset m N u ha hs),add_sub_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Slide
end
