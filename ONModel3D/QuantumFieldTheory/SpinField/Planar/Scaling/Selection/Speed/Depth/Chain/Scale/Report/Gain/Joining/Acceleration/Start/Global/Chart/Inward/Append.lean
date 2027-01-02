module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Transfer

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Inward.Clearance

/-! Adjoin the protected graph inside a free opening, even when it remains inside older marked walls. No old support cell has to be activated again. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Inward

open Network Network.Flow
open Spherical Spherical.Projection
open Spherical.Mixed (Graph)
open Spherical.Atlas (Cell Space)
open Spherical.Projection.Registration (Model)
open Critical (Spacing)
open MeasureTheory
open scoped Classical Topology

variable {κ : Type} {F G : Frame κ} {M : Model F} {g v : Graph}
    {n : ℕ} {A : Finset (Cell n)} {p : Cell n} {d s r : ℝ} {y : Space}

set_option maxHeartbeats 1200000

open Spherical.Projection.Registration (position pool_item pool_point pool_final pool_hole pool_pole)
open Spherical.Projection.Registration.Patch (pair)
local notation "join₀" => Registration.Patch.union g v

theorem union_protected (hg : g.Protected M.guard F.ratio.val)
    (hv : v.Protected M.guard F.ratio.val)
    (h : Clear M g y s) (ht : Inside M v y s) :
    (join₀).Protected M.guard F.ratio.val := by
  have hs (b : Bool) : (pair g v b).Protected M.guard F.ratio.val := by
    cases b
    · exact hg
    exact hv
  intro i j hij
  obtain ⟨⟨a,i⟩,rfl⟩ := (position (pair g v)).surjective i
  obtain ⟨⟨b,j⟩,rfl⟩ := (position (pair g v)).surjective j
  simp only [Registration.Patch.union,Graph.Separate,Graph.Enclosed,pool_point,pool_final,pool_hole]
  by_cases he : a = b
  · subst b
    exact hs a (show i ≠ j by rintro rfl; exact hij rfl)
  cases a <;> cases b
  · exact (he rfl).elim
  · exact (h.meets ht i j).imp_right Or.inr
  · rcases h.meets ht j i with h₁|h₁
    · left; rw [add_comm,dist_comm]; exact h₁
    exact Or.inr (Or.inl h₁)
  exact (he rfl).elim

theorem union_valid (hg : M.Valid Cell.center d A g) (hv : M.Valid Cell.center d {p} v)
    (h : Clear M g y s) (ht : Inside M v y s) :
    M.Valid Cell.center d (insert p A) (join₀) := by
  have hs (b : Bool) :
      M.Valid Cell.center d (insert p A) (pair g v b) := by
    cases b
    · exact Model.recenter hg (fun i hi =>
        ⟨i,Finset.mem_insert_of_mem hi,by rw [dist_self,zero_add]⟩)
    exact Model.recenter hv (fun i hi =>
      ⟨i,Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..) hi,
        by rw [dist_self,zero_add]⟩)
  refine ⟨?_,union_protected hg.2.1 hv.2.1 h ht,?_,?_,?_⟩ <;> intro i <;>
    obtain ⟨⟨b,i⟩,rfl⟩ := (position (pair g v)).surjective i
  · unfold Registration.Patch.union
    rw [pool_item]
    exact (hs b).1 i
  · simp only [Registration.Patch.union,pool_final,pool_point,pool_pole]
    exact (hs b).2.2.1 i
  · simp only [Registration.Patch.union,pool_item]
    exact (hs b).2.2.2.1 i
  simp only [Registration.Patch.union,pool_point,pool_final]
  exact (hs b).2.2.2.2 i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Inward
end
