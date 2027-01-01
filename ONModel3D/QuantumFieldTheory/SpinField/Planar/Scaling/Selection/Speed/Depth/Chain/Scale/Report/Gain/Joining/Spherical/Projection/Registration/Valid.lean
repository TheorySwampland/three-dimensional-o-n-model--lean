module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Model

/-! Admissibility is a Borel predicate. All conditions are evaluated
on the original native labels, before any chart change. -/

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


open QFTInfra.Foundation (radius)

private theorem each_index {E : Type} [MeasurableSpace E] {T : Type} [Countable T]
    {P : E → T → Prop} (h : ∀ i, MeasurableSet {x | P x i}) :
    MeasurableSet {x | ∀ i, P x i} := by
  rw [show {x | ∀ i, P x i} = ⋂ i, {x | P x i} by ext; simp]
  exact .iInter h

private theorem one_index {E T : Type} [MeasurableSpace E] {S : Finset T}
    {P : E → T → Prop} (h : ∀ i, MeasurableSet {x | P x i}) :
    MeasurableSet {x | ∃ i ∈ S, P x i} := by
  rw [show {x | ∃ i ∈ S, P x i} = ⋃ i ∈ S, {x | P x i} by ext; simp]
  exact MeasurableSet.biUnion S.countable_toSet fun i _ => h i

private theorem native_pole (i : Fin n) : Measurable (fun x : Graph.Input n =>
    (Graph.assemble n x).pole i) :=
  (measurable_pi_apply i).comp (measurable_subtypeVal.comp measurable_snd)

private theorem native_item (i : Fin n) : Measurable (fun x : Graph.Input n =>
    (Graph.assemble n x).word.2 i) := (measurable_pi_apply i).comp measurable_fst

private theorem native_hole (D : ℝ) (i : Fin n) :
    Measurable (fun x : Graph.Input n => (Graph.assemble n x).holeScale D i) :=
  (Atlas.unit_smooth.continuous.measurable.comp
    (Item.measurable_center.comp (native_item i))).mul ((Item.measurable_hole D).comp (native_item i))

theorem measurable_protected (D B : ℝ) : MeasurableSet {g : Graph | g.Protected D B} := by
  apply Graph.measurable_pred
  intro n
  change MeasurableSet {x : Graph.Input n | ∀ i j : Fin n, i ≠ j →
    (Graph.assemble n x).Separate D B i j ∨ (Graph.assemble n x).Enclosed D B i j ∨
    (Graph.assemble n x).Enclosed D B j i}
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun j => ?_
  by_cases h : i = j
  · subst j
    simp
  have he (i j : Fin n) :
      MeasurableSet {x : Graph.Input n | (Graph.assemble n x).Enclosed D B i j} :=
    measurableSet_lt (((Graph.measurable_point i).dist (Graph.measurable_point j)).add
      ((Graph.measurable_final B i).const_mul D)) (native_hole D j)
  simp only [h,ne_eq,not_false_eq_true,true_implies]
  exact (measurableSet_lt (((Graph.measurable_final B i).const_mul D).add
    ((Graph.measurable_final B j).const_mul D))
      ((Graph.measurable_point i).dist (Graph.measurable_point j))).union ((he i j).union (he j i))

theorem measurable_internal (D B : ℝ) : MeasurableSet {g : Graph | g.Internal D B} := by
  apply Graph.measurable_pred
  intro n
  exact each_index fun i => measurableSet_le ((Graph.measurable_final B i).const_mul D)
    ((Graph.measurable_point i).dist (native_pole i).neg)

theorem measurable_native : MeasurableSet {g : Graph |
    ∀ i, (g.word.2 i).marks ≠ 0 → radius (g.word.2 i).center ≤ 2} := by
  apply Graph.measurable_pred
  intro n
  change MeasurableSet {x : Graph.Input n | ∀ i : Fin n, (x.1 i).marks ≠ 0 →
    radius (x.1 i).center ≤ 2}
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  simp only [ne_eq,imp_iff_not_or,not_not]
  exact (measurableSet_eq_fun (Item.measurable_marks.comp (native_item i)) measurable_const).union
    (measurableSet_le (Flow.measurable_radius.comp (Item.measurable_center.comp (native_item i)))
      measurable_const)

theorem Model.measurable_valid (M : Model F) (u : I → Atlas.Space) (s : ℝ) (t : Finset I) :
    MeasurableSet {g | M.Valid u s t g} := by
  simp only [Model.Valid,Set.ofPred_and]
  refine (F.measurableSet_tuned.preimage Graph.measurable_word).inter
    ((measurable_protected _ _).inter ((measurable_internal _ _).inter (measurable_native.inter ?_)))
  apply Graph.measurable_pred
  intro n
  change MeasurableSet {x : Graph.Input n | ∀ i : Fin n, ∃ j ∈ t,
    dist ((Graph.assemble n x).point i) (u j) + M.guard*(Graph.assemble n x).finalScale F.ratio.val i ≤ M.radius*s}
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  exact one_index (S := t) fun j =>
    measurableSet_le (((Graph.measurable_point i).dist measurable_const).add
      ((Graph.measurable_final F.ratio.val i).const_mul M.guard)) measurable_const


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
