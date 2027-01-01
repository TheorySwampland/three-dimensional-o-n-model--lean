module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Collar.Swap

/-! A test may also read observed sites on the opposite side
of the cubical cut. Such sites agree on the relevant fiber. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Collar

open Filter Finset Reference
open scoped Classical Topology

open Recovery.Letter (Word)
open Meet.Reading (project)
open Critical.Cut (box_subset)
open Reflect.Readout (Reads Represents expect)
open Carrier (extend restrict_extend)
open Division (Separates)

variable {A : Type} {w n N : ℕ} {S X Y : Finset Site} {x y : Word A N}
    {f g : (Site → A) → ℝ}

variable [Nonempty A]

theorem extend_value (x : Word A N) {i : Site} (hi : i ∈ box N) :
    extend x i = x ⟨i,hi⟩ :=
  congrFun (restrict_extend x) ⟨i,hi⟩

theorem left_value (hS : S ⊆ box N) (hn : n ≤ N) (he : project hS x = project hS y)
    (hx : (X : Set Site) ⊆ (box n : Set Site) ∪ S) (hf : Reads X f) :
    f (extend (swap n x y)) = f (extend x) := by
  refine hf.support fun i hi => ?_
  rcases hx hi with h|h
  · rw [extend_value _ (box_subset hn h),extend_value _ (box_subset hn h)]
    exact ite_eq_left h
  · rw [extend_value _ (hS h),extend_value _ (hS h)]
    exact congrFun (swap_key hS n he) ⟨i,h⟩

theorem right_value (hS : S ⊆ box N) (hY : Y ⊆ box N) (he : project hS x = project hS y)
    (hy : (Y : Set Site) ⊆ (box n : Set Site)ᶜ ∪ S) (hg : Reads Y g) :
    g (extend (swap n x y)) = g (extend y) := by
  refine hg.support fun i hi => ?_
  rw [extend_value _ (hY hi),extend_value _ (hY hi)]
  rcases hy hi with h|h
  · exact ite_eq_right h
  · exact congrFun ((swap_key hS n he).trans he) ⟨i,h⟩

variable [MeasurableSpace A] {q : Letters A}

theorem exchange (hn : n ≤ N) (hS : S ⊆ box N) (hs : box n \ box w ⊆ S) (hY : Y ⊆ box N)
    (hx : (X : Set Site) ⊆ (box n : Set Site) ∪ S) (hf : Reads X f)
    (hy : (Y : Set Site) ⊆ (box n : Set Site)ᶜ ∪ S) (hg : Reads Y g) :
    Exchange (project hS) (Carrier.splice q (box_subset hn) (box w))
      (fun z => f (extend z)) (fun z => g (extend z)) (swap n) :=
  ⟨swap_twice,fun _ _ => swap_key hS n,fun _ _ => splice_pair hn hS hs,
    fun _ _ h => left_value hS hn h hx hf,fun _ _ h => right_value hS hY h hy hg⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Collar
end
