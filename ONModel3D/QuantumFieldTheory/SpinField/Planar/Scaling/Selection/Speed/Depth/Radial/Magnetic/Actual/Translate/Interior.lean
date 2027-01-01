module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate.Mask

/-! The cells retained in the inner region form exactly the
centered sum on the translated record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate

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

variable {A U Z : Type} {m N n s l r a d k : ℕ} {u v : Site}
    {h : τ u (box s) ⊆ box N}
    {b : Word A m × U → Z} {P : Precision}
    {H : Layers A} {R : Finset (Fin (d+1))}

theorem cell_crop (P : Precision) (H : Layers A)
    (h : τ u (box s) ⊆ box N) (h₀ : τ v (box r) ⊆ box (combine s m))
    (x : Word (Word A m × U) N) :
    cellValue P H r (Fibre.fine x) (width m • u + v) =
      cellValue P H r (Fibre.fine (crop h x)) v := by
  have he : τ (width m • u+v) (box r) ⊆ box (combine N m) := by
    rw [← move_twice]
    exact (map_subset_map.mpr h₀).trans (block_place h m)
  rw [fine_crop h,cellValue,cellValue,dite_eq_left he,dite_eq_left h₀]
  refine congrArg (trimmed P H r) (funext fun i => congrArg (Fibre.fine x) (Subtype.ext ?_))
  exact add_assoc ..

theorem center_crop (P : Precision) (H : Layers A) (R : Finset (Fin (d+1)))
    (h : τ u (box s) ⊆ box N) (hr : a+r ≤ s)
    (x : Word (Word A m × U) N) :
    deleted u P H r R (τ (width m • u) (box (combine a m))) x =
      Update.Ring.inner P H R r a (crop h x) := by
  unfold deleted Update.Ring.inner masked
  rw [StatisticalMechanics.move,sum_map]
  refine sum_congr rfl fun v hv => ?_
  change (if keep m r R (width m • u+v-width m • u) then
    cellValue P H r (Fibre.fine x) (width m • u+v) else 0) = _
  rw [add_sub_cancel_left,cell_crop P H h (move_inside hv (combine_add m hr))]

def outside (u : Site) (P : Precision) (H : Layers A) (R : Finset (Fin (d+1)))
    (r a : ℕ) (x : Word (Word A m × U) N) :=
  deleted u P H r R (full m N \ τ (width m • u) (box (combine a m))) x

theorem split_crop (P : Precision) (H : Layers A) (R : Finset (Fin (d+1)))
    (h : τ u (box s) ⊆ box N) (hu : u ∈ box l)
    (ha : 0 < a) (hr : a+r ≤ s) (hN : 16*(l+a) ≤ N) :
    (sheet u P H r R : Word (Word A m × U) N → ℝ) =
      Update.Ring.inner P H R r a ∘ crop h + outside u P H R r a := by
  have hi : τ (width m • u) (box (combine a m)) ⊆ full m N :=
    (block_place (move_inside hu (le_refl (l+a))) m).trans
      (box_subset (Update.Ring.inside m (by omega) hN))
  funext x
  rw [Pi.add_apply,Function.comp_apply,← center_crop P H R h hr]
  unfold sheet outside deleted
  rw [sum_sdiff_eq_sub hi,add_sub_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate
end
