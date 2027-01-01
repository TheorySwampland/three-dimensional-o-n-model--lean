module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Slide.Port
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Degree

/-! The additional boundary restriction neither changes the deletion degree nor brings the exterior observable closer to the local test. -/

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

open Meet.Reading.Orbit.Insertion (Degree)

theorem degree (P : Precision) (H : Layers A) (r m s d : ℕ) (U : Type) (V : Finset Site) :
    Degree 1 (fun R : Finset (Fin (d+1)) =>
      (masked P H r R V : Word (Word A m × U) s → ℝ)) := by
  let g (v : Site) (R : Finset (Fin (d+1))) (x : Word (Word A m × U) s) :=
    if keep m r R v then cellValue P H r (Fibre.fine x) v else 0
  have hg (v : Site) (_ : v ∈ V) : Degree 1 (g v) := by
    by_cases hv : ∃ i : Fin (d+1), mark m r i.val v
    · obtain ⟨i,hi⟩ := hv
      have hs (R : Finset (Fin (d+1))) : keep m r R v ↔ i ∉ R := by
        refine ⟨fun h e => h i e hi,fun h j hj hm => h ?_⟩
        rwa [Fin.ext (Update.Ring.disjoint hi hm)]
      refine Degree.basic {i} (by simp) ?_
      intro R S h
      funext x
      simp only [g,hs,h i (mem_singleton_self _)]
    refine Degree.basic ∅ (by simp) ?_
    intro R S _
    have he (T : Finset (Fin (d+1))) : keep m r T v := fun i _ hi => hv ⟨i,hi⟩
    funext x
    simp only [g,ite_eq_left (he R),ite_eq_left (he S)]
  have he : (fun R => ∑ v ∈ V, g v R) =
      fun R => (masked P H r R V : Word (Word A m × U) s → ℝ) := by
    funext R x
    rw [Finset.sum_apply]
    rfl
  rw [← he]
  exact Degree.sum _ g hg

theorem core_read (P : Precision) (H : Layers A) (R : Finset (Fin (d+1)))
    (N : ℕ) (u : Site) (hr : r ≤ a) :
    ReadsOn (fun i : ↥(box s) => i.val ∈ box (2*a))
      (masked P H r R (core m N a u) : Word (Word A m × U) s → ℝ) := by
  intro x y he
  refine sum_congr rfl fun v hv => ?_
  unfold cellValue
  split
  · split
    · rename_i h
      refine congrArg (trimmed P H r) (funext fun j => fine_read he (atSite h j) ?_)
      exact add_inside (mem_filter.mp hv).1 j.property (combine_add _ (by omega : a+r ≤ 2*a))
    rfl
  rfl

theorem port_read (P : Precision) (H : Layers A) (R : Finset (Fin (d+1)))
    (N : ℕ) (u : Site) (b : Word A m × U → Z) {i : Fin (d+1)}
    (hi : i ∈ R) (hr : r ≤ radius r i.val) :
    Exterior b (7*radius r i.val)
      (masked P H r R (port m N s u \ core m N (radius r i.val) u) :
        Word (Word A m × U) s → ℝ) := by
  intro x y _ he
  refine sum_congr rfl fun v hv => ?_
  by_cases hk : keep m r R v
  · rw [ite_eq_left hk,ite_eq_left hk]
    obtain ⟨hv₁,hv₂⟩ := mem_sdiff.mp hv
    have hv' : v ∉ box (combine (8*radius r i.val) m) :=
      fun h => hk i hi ⟨h,fun ht => hv₂ (mem_filter.mpr ⟨ht,(mem_filter.mp hv₁).2⟩)⟩
    refine cell_agrees P H (combine_add m (by omega :
      7*radius r i.val + r ≤ 8*radius r i.val)) hv' ?_
    exact ungroup_agrees (fun j hj => congrArg Prod.fst
      (he j fun h => hj (box_subset (Nat.sub_le _ _) h)))
  rw [ite_eq_right hk,ite_eq_right hk]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Slide
end
