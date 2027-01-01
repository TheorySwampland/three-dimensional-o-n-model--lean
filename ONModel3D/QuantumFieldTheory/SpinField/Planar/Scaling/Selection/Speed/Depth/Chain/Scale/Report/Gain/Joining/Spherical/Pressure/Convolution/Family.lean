module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Support

/-! Replace every coordinate of a finite product by the corresponding graph
measure. Each replacement uses a test obtained with all other coordinates fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution

open Finset Network Network.Flow
open Mixed (Graph)
open Spherical.Projection.Registration
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {s : ℝ}

open Function

variable {J : Type} [Fintype J] [DecidableEq J]

theorem by_slots (M : Model F) (s : ℝ) (A : J → Graph → Prop)
    (B : (J → N Graph) → Prop) (x : J → N Graph)
    (h : ∀ y i, (∀ g, A i g → B (update y i (M.raw s g))) → B (update y i (x i)))
    (h₀ : ∀ g : J → Graph, (∀ i, A i (g i)) → B fun i => M.raw s (g i)) : B x := by
  have aux (t : Finset J) : ∀ y : J → N Graph, (∀ i ∈ t, y i = x i) →
      (∀ i ∉ t, ∃ g, A i g ∧ y i = M.raw s g) → B y := by
    induction t using Finset.induction_on with
    | empty =>
      intro y _ hy
      choose g hg he using fun i => hy i (notMem_empty _)
      rw [funext he]
      exact h₀ g hg
    | @insert i t hi ih =>
      intro y hs ht
      have he : update y i (x i) = y := by
        rw [← hs i (mem_insert_self ..),update_eq_self]
      rw [← he]
      refine h y i fun g hg => ih _ ?_ ?_
      · intro j hj
        have hj' : j ≠ i := fun hji => hi (hji ▸ hj)
        rw [update_of_ne hj']
        exact hs j (mem_insert_of_mem hj)
      intro j hj
      by_cases hji : j = i
      · subst j
        exact ⟨g,hg,update_self ..⟩
      rw [update_of_ne hji]
      exact ht j (by simp only [mem_insert,hji,hj,or_self,not_false_eq_true])
  exact aux univ x (fun _ _ => rfl) fun i hi => (hi (mem_univ _)).elim

variable [Nonempty J]

omit [DecidableEq J] in
theorem Carried.collect (M : Model F) (s : ℝ)
    {A : J → Graph → Prop} {P : Graph → Prop} {x : J → N Graph}
    (hx : ∀ j, Carried (A j) (x j)) (hp : ∀ g : J → Graph, (∀ j, A j (g j)) → P (pool g)) :
    Carried P (M.collect s J x) := by
  let _ := Classical.decEq J
  refine by_slots M s A (fun y => Carried P (M.collect s J y)) x ?_ ?_
  · intro y i h
    exact (hx i).push M s (collect_pull M s y i) h
  intro g hg
  rw [M.collect_raw]
  exact Carried.raw M s (hp g hg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution
end
