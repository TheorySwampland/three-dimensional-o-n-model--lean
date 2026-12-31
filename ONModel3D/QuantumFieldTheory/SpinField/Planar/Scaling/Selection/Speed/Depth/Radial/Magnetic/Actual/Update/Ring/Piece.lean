module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Separate

/-! Inside a chosen empty annulus the two masked sums are literally
the same function. The difference from the full masked sum reads
only exterior sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring

open Finset
open Recovery.Layer.Band (domain)
open Recovery.Layer.Band.Tree (combine extract grid index_iff)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier.Balance
open scoped Classical

variable {A U Z : Type} {m N r d s a : ℕ} (P : Precision) (H : Layers A)
    (R : Finset (Fin (d+1)))

def inner (r a : ℕ) (x : Word (Word A m × U) N) :=
  masked P H r R (box (combine a m)) x

def outer (r a : ℕ) (x : Word (Word A m × U) N) :=
  masked P H r R (full m N \ box (combine a m)) x

theorem split (ha : 0 < a) (hN : 16*a ≤ N) :
    (panel P H r R : Word (Word A m × U) N → ℝ) =
      inner P H R r a + outer P H R r a := by
  funext x
  rw [Pi.add_apply]
  unfold inner outer panel masked
  rw [sum_sdiff_eq_sub (show box (combine a m) ⊆ full m N from
    box_subset (inside m ha hN)),add_sub_cancel]

theorem fine_read {x y : Word (Word A m × U) N}
    (he : ∀ i : ↥(box N), i.val ∈ box a → x i = y i)
    (j : ↥(box (combine N m))) (hj : j.val ∈ box (combine a m)) :
    Fibre.fine x j = Fibre.fine y j := by
  let i := ((grid N m).symm j).1
  exact congrFun (congrArg Prod.fst (he i (index_iff.mpr hj))) ((grid N m).symm j).2

theorem inside_read (hr : r ≤ a) :
    ReadsOn (fun i : ↥(box N) => i.val ∈ box (2*a))
      (inner P H R r a : Word (Word A m × U) N → ℝ) := by
  intro x y he
  refine sum_congr rfl fun v hv => ?_
  unfold cellValue
  split
  · split
    · rename_i h
      refine congrArg (trimmed P H r) (funext fun j => fine_read he (atSite h j) ?_)
      exact add_inside hv j.property (combine_add _ (by omega : a+r ≤ 2*a))
    rfl
  rfl

theorem inside_project (h : s ≤ N) (hr : a+r ≤ s) :
    (inner P H R r a : Word (Word A m × U) N → ℝ) = inner P H R r a ∘ extract h := by
  funext x
  refine sum_congr rfl fun v hv => ?_
  unfold cellValue
  rw [dite_eq_left (move_inside hv (combine_add m (hr.trans h))),
    dite_eq_left (move_inside hv (combine_add m hr))]
  rfl

theorem outside_read (b : Word A m × U → Z) {i : Fin (d+1)}
    (hi : i ∈ R) (hr : r ≤ radius r i.val) :
    Exterior b (7*radius r i.val)
      (outer P H R r (radius r i.val) : Word (Word A m × U) N → ℝ) := by
  intro x y _ he
  refine sum_congr rfl fun v hv => ?_
  by_cases hk : keep m r R v
  · rw [ite_eq_left hk,ite_eq_left hk]
    have hv' : v ∉ box (combine (8*radius r i.val) m) :=
      fun h => hk i hi ⟨h,(mem_sdiff.mp hv).2⟩
    refine cell_agrees P H (combine_add m (by omega :
      7*radius r i.val + r ≤ 8*radius r i.val)) hv' ?_
    exact ungroup_agrees (fun j hj => congrArg Prod.fst
      (he j fun h => hj (box_subset (Nat.sub_le _ _) h)))
  rw [ite_eq_right hk,ite_eq_right hk]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring
end
