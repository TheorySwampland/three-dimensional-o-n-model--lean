module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Slide.Shuffle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate.Exterior


/-! The discarded part of the translated panel depends only on hidden letters beyond the protected annulus. -/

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

open Recovery.Layer.Band.Tree (grid child)
variable {e : Equiv.Perm ↥(box N)}

theorem Fits.agree (he : Fits u s e) (ha : a ≤ s)
    {x y : Word (Word A m × U) N}
    (hxy : ∀ i : ↥(box N), i.val ∉ box a → x i = y i)
    (j : ↥(box (combine N m))) (hj : j.val - width m • u ∉ box (combine a m)) :
    Fibre.fine ((turn _ e).symm x) j = Fibre.fine ((turn _ e).symm y) j := by
  let i := ((grid N m).symm j).1
  let v := ((grid N m).symm j).2
  have hi : (e.symm i).val ∉ box a := by
    intro hi
    have hc : child m i.val v = j.val := congrArg Subtype.val ((grid N m).apply_symm_apply j)
    have h₁ := he (e.symm i) (box_subset ha hi)
    rw [Equiv.apply_symm_apply] at h₁
    apply hj
    rw [← hc,child,h₁,smul_add,add_assoc,add_sub_cancel_left]
    exact (grid a m (⟨_,hi⟩,v)).property
  exact congrFun (congrArg Prod.fst (hxy (e.symm i) hi)) v

theorem Fits.cell (he : Fits u s e) (ha : 7*a ≤ s) (hr : r ≤ a)
    (P : Precision) (H : Layers A)
    {x y : Word (Word A m × U) N}
    (hxy : ∀ i : ↥(box N), i.val ∉ box (7*a) → x i = y i)
    (hv : v - width m • u ∉ box (combine (8*a) m)) :
    cellValue P H r (Fibre.fine ((turn _ e).symm x)) v =
      cellValue P H r (Fibre.fine ((turn _ e).symm y)) v := by
  unfold cellValue
  split
  · rename_i h
    refine congrArg (trimmed P H r) (funext fun j => he.agree ha hxy (atSite h j) ?_)
    intro hj
    have hh : v+j.val-width m • u ∈ box (combine (7*a) m) := hj
    rw [add_sub_right_comm] at hh
    exact hv (by
      simpa only [add_neg_cancel_right] using add_inside hh (neg_inside j.property) (combine_add m (by omega : 7*a+r ≤ 8*a)))
  rfl

theorem Fits.outside (he : Fits u s e)
    (P : Precision) (H : Layers A) (R : Finset (Fin (d+1)))
    (b : Word A m × U → Z) {i : Fin (d+1)}
    (hi : i ∈ R) (hr : r ≤ radius r i.val) (ha : 7*radius r i.val ≤ s) :
    Exterior b (7*radius r i.val)
      (Translate.outside u P H R r (radius r i.val) ∘ (turn _ e).symm) := by
  intro x y _ hxy
  refine sum_congr rfl fun v hv => ?_
  by_cases hk : keep m r R (v-width m • u)
  · rw [ite_eq_left hk,ite_eq_left hk]
    have h₀ : v-width m • u ∉ box (combine (radius r i.val) m) := by
      intro h₀
      have ht := (mem_move (width m • u) _).mpr h₀
      rw [add_sub_cancel] at ht
      exact (mem_sdiff.mp hv).2 ht
    exact he.cell ha hr P H (fun j hj => hxy j (fun hh =>
      hj (box_subset (Nat.sub_le _ _) hh))) (fun h => hk i hi ⟨h,h₀⟩)
  rw [ite_eq_right hk,ite_eq_right hk]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Slide
end
