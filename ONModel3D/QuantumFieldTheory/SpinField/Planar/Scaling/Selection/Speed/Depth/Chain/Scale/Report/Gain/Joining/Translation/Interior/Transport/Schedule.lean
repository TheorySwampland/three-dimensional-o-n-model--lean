module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Available
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Remainder

/-! Keep the same order of unvisited locations after every first hit. Their omitted cells are exactly the complement of the current ordinary integration region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

open Finset Network Network.Flow
open Acceleration.Start.Local (region site)
open Translation.Reversal.Monomial (unassigned)
open scoped Classical

variable {V : Finset Site} {S : Finset ↥V} {i : ↥V}

def pending (S : Finset ↥V) : List ↥V :=
  (univ : Finset ↥V).toList.filter (fun j => decide (j ∉ S))

theorem pending_mem (S : Finset ↥V) (i : ↥V) : i ∈ pending S ↔ i ∉ S := by
  simp [pending]

theorem pending_unique (S : Finset ↥V) : (pending S).Nodup :=
  (Finset.nodup_toList _).filter _

theorem pending_sites (S : Finset ↥V) : named (pending S) = unassigned V S :=
  unassigned_named (pending_mem S)

private theorem filter_mark (S : Finset ↥V) (i : ↥V) (l : List ↥V)
    (hl : l.Nodup) :
    l.filter (fun j => decide (j ∉ insert i S)) =
      (l.filter (fun j => decide (j ∉ S))).erase i := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    obtain ⟨hj,hl'⟩ := List.nodup_cons.mp hl
    by_cases he : j = i
    · subst j
      have hh : i ∉ l.filter (fun k => decide (k ∉ S)) :=
        fun h => hj (List.mem_filter.mp h).1
      have hr := ih hl'
      rw [List.erase_of_not_mem hh] at hr
      rw [List.filter_cons,List.filter_cons,hr]
      by_cases hi : i ∈ S
      · rw [ite_eq_right (by simp),ite_eq_right (by simp [hi]),List.erase_of_not_mem hh]
      · rw [ite_eq_right (by simp),ite_eq_left (by simp [hi]),List.erase_cons_head]
    have hj'' : decide (j ∉ insert i S) = decide (j ∉ S) := by simp [he]
    rw [List.filter_cons,List.filter_cons,ih hl',hj'']
    split
    · exact (List.erase_cons_tail (show ¬(j == i) by simpa using he)).symm
    · rfl

theorem pending_add (S : Finset ↥V) (i : ↥V) :
    pending (insert i S) = (pending S).erase i :=
  filter_mark S i _ (Finset.nodup_toList _)

theorem pending_region (r : ℝ) (S : Finset ↥V) :
    regionSet (Set.univ \ region r (named (pending S))) = (Cell.choose r V).cell S none := by
  ext ⟨w,y⟩
  change (y ∈ Set.univ ∧ site r y ∉ named (pending S)) ↔ (Cell.choose r V).pick S (w,y) = none
  constructor
  · intro h
    by_cases hv : site r y ∈ V
    · let j : ↥V := ⟨site r y,hv⟩
      have hj : j ∈ S := by
        by_contra hg
        exact h.2 ((mem_named j _).mpr ((pending_mem S j).mpr hg))
      exact Cell.choose_seen S _ j rfl hj
    exact Cell.choose_none _ _ hv
  intro h
  refine ⟨Set.mem_univ _,fun hm => ?_⟩
  obtain ⟨j,hj,he⟩ := mem_image.mp hm
  have hg := (Cell.choose_iff (r := r) S w y j).mpr
    ⟨he.symm,(pending_mem S j).mp (List.mem_toFinset.mp hj)⟩
  rw [h] at hg
  contradiction

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
