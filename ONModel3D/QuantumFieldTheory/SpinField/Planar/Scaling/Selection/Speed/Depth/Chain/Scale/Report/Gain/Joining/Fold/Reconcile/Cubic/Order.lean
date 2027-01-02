module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Action
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-! Keep a separate index for every occurrence of a mark, including repetitions.
An arbitrary list permutation changes only those indices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic

open Finset
open Survey (Index)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open scoped Classical

theorem mark_one (u : Signal.Mark) : turnMark 1 u = u := by
  rw [turnMark,Prod.fst_one,map_one]
  rfl

theorem sign_one (w : List Signal.Mark) : sign 1 w = 1 :=
  prod_eq_one fun _ _ => rfl

theorem sign_map (a : Group3) (w : List Signal.Mark) :
    sign a w = (w.map (fun u => a.2.sign u.2.2)).prod :=
  Fin.prod_univ_fun_getElem w (fun u => a.2.sign u.2.2)

private theorem match_indices {w w' : List Signal.Mark} (h : w.Perm w') :
    ∃ e : Index w ≃ Index w', ∀ i, w'.get (e i) = w.get i := by
  induction h with
  | nil => exact ⟨Equiv.refl _,fun _ => rfl⟩
  | @cons x l l' _ ih =>
    obtain ⟨e,he⟩ := ih
    let d := (finSuccEquiv l.length).trans (e.optionCongr.trans (finSuccEquiv l'.length).symm)
    refine ⟨d,?_⟩
    intro i
    refine Fin.cases ?_ (fun t => ?_) i
    · rfl
    have hd : d t.succ = (e t).succ := by simp [d]
    rw [hd,List.get_cons_succ',List.get_cons_succ']
    exact he t
  | swap x y l =>
    refine ⟨Equiv.swap (0 : Fin (l.length+2)) 1,?_⟩
    intro i
    refine Fin.cases ?_ (fun t => ?_) i
    · rw [Equiv.swap_apply_left]
      rfl
    refine Fin.cases ?_ (fun j => ?_) t
    · rw [show (0 : Fin (l.length+1)).succ = (1 : Fin (l.length+2)) from rfl,Equiv.swap_apply_right]
      rfl
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (Fin.succ_succ_ne_one _)]
    rfl
  | trans _ _ ih ih' =>
    obtain ⟨e,he⟩ := ih
    obtain ⟨f,hf⟩ := ih'
    exact ⟨e.trans f,fun i => (hf (e i)).trans (he i)⟩

theorem order_of_perm {w w' : List Signal.Mark} (h : w.Perm w') :
    Nonempty (Matching 1 w w') := by
  obtain ⟨e,he⟩ := match_indices h
  exact ⟨⟨e,fun i => (he i).trans (mark_one _).symm⟩⟩

theorem sites_of_perm {A : Type} [Fintype A] {b : ℕ} (K : Reference.Channel b A)
    (Y : Signal.Mark → ℕ × Finset Site) {w w' : List Signal.Mark} (h : w.Perm w') :
    Survey.sites K Y w = Survey.sites K Y w' := by
  obtain ⟨e,he⟩ := match_indices h
  ext z
  simp only [Survey.sites,mem_biUnion,mem_univ,true_and]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨e i,by rw [he]; exact hi⟩
  rintro ⟨i,hi⟩
  obtain ⟨t,rfl⟩ := e.surjective i
  exact ⟨t,by rw [← he]; exact hi⟩

theorem match_map {a : Group3} {w w' : List Signal.Mark} (h : (w.map (turnMark a)).Perm w') :
    Nonempty (Matching a w w') := by
  obtain ⟨e,he⟩ := match_indices h
  let p := Matching.mapped a w
  exact ⟨⟨p.order.trans e,fun i => (he (p.order i)).trans (p.place i)⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic
end
