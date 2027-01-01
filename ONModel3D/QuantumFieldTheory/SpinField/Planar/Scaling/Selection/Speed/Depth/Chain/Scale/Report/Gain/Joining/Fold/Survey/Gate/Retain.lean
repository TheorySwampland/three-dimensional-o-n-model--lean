module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Scope

/-! The microscopic density and its normalizing constant stay fixed when the previously used trees are added to the retained rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset MeasureTheory StatisticalMechanics NonGaussian
open Frontier (Bounded Ordered)
open Raw (Draw Evidence Panel Pair Weight)
open Raw.Exchange (Access patch Aligned splice Fits Carries)
open Delete (Knows Neutral shrink)
open Shield.Tree (Balls)
open March (Zone Closed)
open scoped Classical ENNReal

variable {I : Type} {A : I → Type} {Λ S : Finset Site} {R P : Finset I}
    {i j : I} {B : Board Λ A} {x y z : Draw Λ (∀ i, A i)}
    {D F : Evidence (∀ i, A i)}

variable [Fintype I] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {K : Ordered I A (Pattern 2 Λ)}
    {w : Weight Λ (∀ i, A i)} {d : Bias B} {u : Scope B}

namespace Scope

omit [Fintype I] [∀ i, Nonempty (A i)] [∀ i, MeasurableSpace (A i)]
    [∀ i, MeasurableSingletonClass (A i)] in
theorem union_closed (u : Scope B) (hk : B.Feeds K) (hc : K.Closed P) :
    K.Closed (P ∪ u.cells) := by
  intro η i hi x y he
  rcases mem_union.mp hi with hi|hi
  · exact hc η i hi x y fun j hj => he j (mem_union_left _ hj)
  refine hk i (η,x) (η,y) ⟨fun j hj => ?_,fun _ _ => rfl⟩
  change B.letter j (x j) (y j)
  rw [he j (mem_union_right _ (u.branch i hi j hj))]
  exact (B.equiv j).refl _

def keep (u : Scope B) (hk : B.Feeds K) (h : Neutral P w ν K d) :
    Neutral (P ∪ u.cells) w ν K d where
  closed := u.union_closed hk h.closed
  rows := h.rows
  priced := h.priced.trans subset_union_left
  carries := h.carries
  factor := h.factor
  supports η x y he := h.supports η x y fun j hj => he j (mem_union_left _ hj)
  measurable := h.measurable
  positive := h.positive
  bound := h.bound
  value := h.value

omit [Fintype I] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, MeasurableSpace (A i)]
    [∀ i, MeasurableSingletonClass (A i)] in
theorem prior_knows (u : Scope B) (hd : Knows P D) : Knows (P ∪ u.cells) (u.prior D) :=
  fun _ _ he => ⟨hd _ _ (fun j hj => he j (mem_union_left _ hj)),
    fun j hj => he j (mem_union_right _ hj)⟩

omit [Fintype I] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, MeasurableSpace (A i)]
    [∀ i, MeasurableSingletonClass (A i)] in
theorem retain (u : Scope B) (hd : Knows P D) : Knows (P ∪ u.cells) D :=
  fun _ _ he => hd _ _ fun j hj => he j (mem_union_left _ hj)

end Scope

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
