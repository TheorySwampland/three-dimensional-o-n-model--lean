module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre.Cut

/-! Cut the central block and the extensive energy at a common layer.
The extensive error is summed once over layers and once over sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring

open Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain (mean_lift)
open Chain.Scale.Report.Gain.Carrier (Decays energy)
open Chain.Scale.Report.Gain.Carrier.Balance
open Meet.Taylor (table)
open Real (exp)
open scoped Classical

variable {A U : Type} {m N r k d : ℕ} {P : Precision}
    {δ D : ℝ} {H : Layers A}

theorem partial_stub (P : Precision) (H : Layers A) (hr : r ≤ N) (x : Word A N) :
    partialWord (stub P H r) N x = trimmed P H r (extract hr x) := by
  let e : ↥(range (r+1)) → ↥(range (N+1)) := fun j =>
    ⟨j.val,range_mono (Nat.succ_le_succ hr) j.property⟩
  have he : Function.Injective e := fun _ _ h =>
    Subtype.ext (congrArg (fun j : ↥(range (N+1)) => j.val) h)
  symm
  unfold trimmed partialWord
  refine sum_of_injOn e he.injOn (fun _ _ => mem_coe.mpr (mem_univ _))
    (fun j _ hj => ?_) (fun j _ => ?_)
  · have ht : ¬ j.val ≤ r := fun h =>
      hj ⟨⟨j.val,mem_range.mpr (Nat.lt_succ_iff.mpr h)⟩,mem_coe.mpr (mem_univ _),Subtype.ext rfl⟩
    exact ite_eq_right ht
  have hj : (e j).val ≤ r := Nat.lt_succ_iff.mp (mem_range.mp j.property)
  rw [stub,ite_eq_left hj]
  rfl

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} (hq : ∀ S x, 0 < entries q S x)

theorem partial_error (hk : 0 < k) (hd : 0 < δ) (hD : D ≤ P.H)
    (hf : Decays q ((P.reserve+1)*k) δ D H) (he : exp (-(δ*r)) ≤ P.E)
    (hr : r ≤ N) (hN : Within P N) :
    Moment (table q hq (box N)) k (P.err 2)
      (fun x => partialWord H N x - trimmed P H r (extract hr x)) := by
  let S := ↥(range (N+1))
  let g (j : S) (x : Word A N) :=
    let y := extract (Nat.lt_succ_iff.mp (mem_range.mp j.property)) x
    H j.val y - stub P H r j.val y
  have h (j : S) (_ : j ∈ univ) : Moment (table q hq (box N)) k (P.err 1) (g j) := by
    have ht : Image (table q hq (box N)) (table q hq (box j.val))
        (extract (Nat.lt_succ_iff.mp (mem_range.mp j.property))) :=
      Image.of_mean (mean_lift hq (box_subset (Nat.lt_succ_iff.mp (mem_range.mp j.property))))
    exact (ht.moment (fun y => H j.val y - stub P H r j.val y)).mpr
      (stub_moment hq hk hd hD hf he _)
  have hs := Moment.total _ hk (show ((univ : Finset S).card:ℝ) ≤ P.H by
    rw [card_univ,Fintype.card_coe,card_range]; exact hN.length) h
  simp_rw [← partial_stub P H hr,partialWord,← sum_sub_distrib]
  exact hs

theorem central_error (hh : Homogeneous q) (hk : 0 < k) (hd : 0 < δ) (hD : D ≤ P.H)
    (hf : Decays q ((P.reserve+1)*k) δ D H) (he : exp (-(δ*r)) ≤ P.E)
    (hr : r ≤ N) (hN : Within P (combine N m)) :
    Moment (table q hq (box (combine N m))) k (P.err 3)
      (fun x => central m N H x -
        central m r (trimLayer P H) (extract (combine_mono m hr) x)) := by
  let g (v : ↥(box m)) (x : Word A (combine N m)) :=
    let y := crop (move_inside v.property (child_room m N)) x
    partialWord H N y - trimmed P H r (extract hr y)
  have h (v : ↥(box m)) (_ : v ∈ univ) :
      Moment (table q hq (box (combine N m))) k (P.err 2) (g v) :=
    ((table_crop hq hh (move_inside v.property (child_room m N))).moment
      (fun y => partialWord H N y - trimmed P H r (extract hr y))).mpr
      (partial_error hq hk hd hD hf he hr (hN.lower (le_combine N m)))
  have hs := Moment.total _ hk (show ((univ : Finset ↥(box m)).card:ℝ) ≤ P.H by
    rw [card_univ,Fintype.card_coe]; exact (hN.lower (Nat.le_add_left _ _)).volume) h
  simp_rw [central,← sum_sub_distrib]
  exact hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring
end
