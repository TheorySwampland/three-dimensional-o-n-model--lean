module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Pool

/-! The pooling map is Borel. Condition on the finite vector of
word lengths before applying the fixed permutations of coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)

namespace Registration

variable {κ : Type} {F : Frame κ} {I J : Type} {n b : ℕ}
    {L D A p B s H r σ : ℝ}


private def vacant (n : ℕ) : Graph.Input n :=
  (fun _ => blank,⟨fun _ => (show Atlas.Face from (0,true)).normal,
    fun _ => Atlas.Face.normal_norm _⟩)

private def slice (n : ℕ) (g : Graph) : Graph.Input n :=
  if h : g.word.1 = n then h ▸ (Graph.code g).2 else vacant n

private theorem slice_at (n : ℕ) (x : Graph.Input n) :
    slice n (Graph.assemble n x) = x := by
  rw [slice,dite_eq_left (show (Graph.assemble n x).word.1 = n from rfl)]
  rfl

private theorem rebuild (g : Graph) : Graph.assemble g.word.1 (slice g.word.1 g) = g := by
  rw [slice,dite_eq_left rfl]
  rfl

private theorem measurable_slice (n : ℕ) : Measurable (slice n) := by
  apply Graph.measurable
  intro m
  by_cases h : m = n
  · subst m
    have he : slice n ∘ Graph.assemble n = id := funext (slice_at n)
    rw [he]
    exact measurable_id
  · have he : slice n ∘ Graph.assemble m = fun _ => vacant n := by
      funext x
      rw [Function.comp_apply,slice,dite_eq_right (show (Graph.assemble m x).word.1 ≠ n from h)]
    rw [he]
    exact measurable_const

variable [Fintype J]

private theorem fixed (k : J → ℕ) :
    Measurable (fun x : ∀ j, Graph.Input (k j) => pool fun j => Graph.assemble _ (x j)) := by
  let e := (Fintype.equivFin (Σ j, Fin (k j))).symm
  let a (x : ∀ j, Graph.Input (k j)) := fun i => (x (e i).1).1 (e i).2
  let b (x : ∀ j, Graph.Input (k j)) : Graph.Poles (Fintype.card (Σ j, Fin (k j))) :=
    ⟨fun i => (x (e i).1).2.val (e i).2,fun i => (x (e i).1).2.property (e i).2⟩
  refine (Graph.measurable_assemble (Fintype.card (Σ j, Fin (k j)))).comp
    ((show Measurable a from ?_).prodMk (show Measurable b from ?_))
  · refine measurable_pi_iff.mpr fun i => ?_
    exact (measurable_pi_apply (e i).2).comp (measurable_fst.comp (measurable_pi_apply (e i).1))
  refine Measurable.subtype_mk (measurable_pi_iff.mpr fun i => ?_)
  exact (measurable_pi_apply (e i).2).comp
    (measurable_subtypeVal.comp (measurable_snd.comp (measurable_pi_apply (e i).1)))

theorem measurable_pool : Measurable (pool (J := J)) := by
  let f (x : (J → ℕ) × (J → Graph)) :=
    pool fun j => Graph.assemble (x.1 j) (slice (x.1 j) (x.2 j))
  have hf : Measurable f := measurable_from_prod_countable_right fun k =>
    (fixed k).comp (measurable_pi_iff.mpr fun j =>
      (measurable_slice (k j)).comp (measurable_pi_apply j))
  have he : pool (J := J) = f ∘ fun g => (fun j => (g j).word.1,g) := by
    funext g
    simp only [Function.comp_apply,f,rebuild]
  rw [he]
  exact hf.comp ((measurable_pi_iff.mpr fun j =>
    measurable_length.comp (Graph.measurable_word.comp (measurable_pi_apply j))).prodMk measurable_id)


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
