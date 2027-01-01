module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate.Interior

/-! Deleting around a neighboring origin still leaves a gap
between the two charged pieces at the original origin. -/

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

theorem beyond (hv : v - width m • u ∉ box (combine (8*a) m))
    (hu : u ∈ box l) (hl : l ≤ a) :
    v ∉ box (combine (8*a-l) m) := by
  intro he
  have ht := block_place (move_inside (neg_inside hu) (show l+(8*a-l) ≤ 8*a by omega)) m
  have hh := ht ((mem_move _ v).mpr he)
  rw [smul_neg,add_comm,← sub_eq_add_neg] at hh
  exact hv hh

theorem outside_reads (P : Precision) (H : Layers A) (R : Finset (Fin (d+1)))
    (b : Word A m × U → Z) {i : Fin (d+1)}
    (hi : i ∈ R) (hu : u ∈ box l) (hl : l ≤ radius r i.val)
    (hr : r ≤ radius r i.val) :
    Exterior b (7*radius r i.val-l)
      (outside u P H R r (radius r i.val) : Word (Word A m × U) N → ℝ) := by
  intro x y _ he
  refine sum_congr rfl fun v hv => ?_
  by_cases hk : keep m r R (v-width m • u)
  · rw [ite_eq_left hk,ite_eq_left hk]
    have h₀ : v-width m • u ∉ box (combine (radius r i.val) m) := by
      intro h₀
      have ht := (mem_move (width m • u) _).mpr h₀
      rw [add_sub_cancel] at ht
      exact (mem_sdiff.mp hv).2 ht
    have hv' := beyond (fun h => hk i hi ⟨h,h₀⟩) hu hl
    refine cell_agrees P H (combine_add m (by omega :
      7*radius r i.val-l + r ≤ 8*radius r i.val-l)) hv' ?_
    exact ungroup_agrees (fun j hj => congrArg Prod.fst
      (he j fun h => hj (box_subset (Nat.sub_le _ _) h)))
  rw [ite_eq_right hk,ite_eq_right hk]

theorem exterior_shrink {X : Type} {b : X → Z} {f : Word X N → ℝ}
    (h : Exterior b n f) (hn : a ≤ n) : Exterior b a f :=
  fun x y hxy he => h x y hxy fun j hj => he j (fun ha =>
    hj (box_subset (Nat.sub_le_sub_right hn _) ha))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate
end
