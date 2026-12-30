module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Layer

/-! The coarse symbol stays visible at every site of a table. An arbitrary subset also displays its fine symbol. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset Meet
open scoped Classical

variable {A B : Type} {S U W : Finset Site} {i : Site}

def shown [Nonempty A] (U : Finset Site) (x : Pattern (A × B) S) : Pattern (A × B) S :=
  fun j => (if j.val ∈ U then (x j).1 else Classical.choice inferInstance,(x j).2)

def nearby [Nonempty A] (W : Finset Site) (x : Pattern A S) : Pattern A S :=
  fun j => if j.val ∈ W then x j else Classical.choice inferInstance

def put (i : Site) (z : Pattern (A × B) S × A) : Pattern (A × B) S :=
  fun j => (if j.val = i then z.2 else (z.1 j).1,(z.1 j).2)

variable [Nonempty A] [Nonempty B]

def symbol (i : Site) (x : Pattern (A × B) S) : A := (fill x i).1

omit [Nonempty B] in
theorem shown_shown (h : U ⊆ W) (x : Pattern (A × B) S) : shown U (shown W x) = shown U x := by
  funext j
  by_cases hj : j.val ∈ U
  · simp [shown,hj,h hj]
  simp [shown,hj]

theorem put_eq (hi : i ∈ S) (U : Finset Site) :
    put (A := A) (B := B) (S := S) i ∘ joint (shown U) (symbol i) = shown (insert i U) := by
  funext x j
  by_cases hj : j.val = i
  · have he : (⟨i,hi⟩ : ↥S) = j := Subtype.ext hj.symm
    simp [put,joint,shown,symbol,fill_apply x hi,hj,he]
  simp [put,joint,shown,hj]

theorem recover_eq (hi : i ∈ S) (U : Finset Site) :
    joint (shown (A := A) (B := B) (S := S) U) (symbol i) ∘ shown (insert i U) =
      joint (shown U) (symbol i) := by
  funext x
  refine Prod.ext (shown_shown (subset_insert ..) x) ?_
  change symbol i (shown (insert i U) x) = symbol i x
  simp [symbol,fill_apply _ hi,shown]

theorem prior_local (W U : Finset Site) :
    Local W (nearby W ∘ shown (A := A) (B := B) (S := S) U) := by
  intro x y h
  funext j
  by_cases hj : j.val ∈ W
  · simp [nearby,shown,hj,h j hj]
  simp [nearby,hj]

theorem joint_local (hi : i ∈ S) (hw : i ∈ W) (U : Finset Site) :
    Local W (joint (nearby W ∘ shown (A := A) (B := B) (S := S) U) (symbol i)) := by
  intro x y h
  refine Prod.ext (prior_local W U x y h) ?_
  change symbol i x = symbol i y
  rw [symbol,symbol,fill_apply _ hi,fill_apply _ hi,h _ hw]

theorem symbol_fresh [Fintype A] [Fintype B] (hi : i ∈ S) (hu : i ∉ U) :
    Fresh univ (shown (A := A) (B := B) (S := S) U) (symbol i) := by
  intro x _ b
  let j : ↥S := ⟨i,hi⟩
  let y := Function.update x j (b,(x j).2)
  refine ⟨y,mem_univ _,?_,?_⟩
  · funext k
    by_cases hk : k = j
    · subst k
      simp [shown,y,j,hu]
    simp [shown,y,Function.update_of_ne hk]
  rw [symbol,fill_apply _ hi]
  change (y j).1 = b
  rw [show y j = (b,(x j).2) from Function.update_self ..]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
