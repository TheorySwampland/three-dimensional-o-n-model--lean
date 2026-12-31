module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Observe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Rows

/-! Separate earlier and later ledger rows at a fixed antichain.
The entire corrected history can be used at each parent. Only the
letter projection of a stopped daughter matters for the later rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory StatisticalMechanics NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

namespace Physical

variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ}
    [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {L : Experiment.Layout m}
    {A P S : Finset L.Index} {r r' : Experiment.Rows L B}
    {t : Balance.Track B ρ J b G}

def Closed (P : Finset L.Index) : Prop :=
  ∀ z : ↥L.nodes, Sum.inr z ∈ P → ∀ d, daughter L z d ∈ P

structure Partition (A P S : Finset L.Index) : Prop where
  closed : Closed P
  stops : A ⊆ P
  apart : Disjoint P S
  parents : ∀ x, Sum.inl x ∉ S
  children : ∀ z : ↥L.nodes, Sum.inr z ∈ S → ∀ d, daughter L z d ∈ A ∪ S

theorem row_eq {i : ↥L.nodes} {x y : L.State B U} (h : feed b x i = feed b y i)
    (η θ : Pattern 2 L.region) :
    (r.book t).kernel (.inr i) η x = (r.book t).kernel (.inr i) θ y := by
  rcases i with ⟨⟨_|k,z⟩,hz⟩
  · rw [feed_zero,feed_zero] at h
    exact congrArg J h
  rw [feed_succ,feed_succ] at h
  exact congrArg (History.retarget t (r.rule k z)) h

theorem Closed.book (h : Closed P) : (r.book t).Closed P := by
  rintro η (i|i) hi x y he
  · rfl
  exact row_eq (funext fun d => common (he _ (h i hi d))) η η

theorem Partition.fence (h : Partition A P S) :
    (r.book t).Fence P S (stopped A b) where
  closed := h.closed.book
  apart := h.apart
  reads x y he := funext fun i => common (he _ (h.stops i.property))
  local_row := by
    rintro (i|i) hi η θ x y hr hs
    · exact (h.parents i hi).elim
    refine row_eq (funext fun d => ?_) η θ
    rcases mem_union.mp (h.children i hi d) with ha|ha
    · exact congrFun hr ⟨_,ha⟩
    exact common (hs _ ha)

def Shared (r r' : Experiment.Rows L B) (S : Finset L.Index) : Prop :=
  ∀ i z, ∀ h : (i+1,z) ∈ L.nodes, Sum.inr ⟨(i+1,z),h⟩ ∈ S → r'.rule i z = r.rule i z

theorem Partition.shared (h : Partition A P S) (hh : Shared r r' S) :
    ∀ i ∈ S, ∀ η θ x, (r'.book t).kernel i η x = (r.book t).kernel i θ x := by
  rintro (i|⟨⟨_|k,z⟩,hz⟩) hi η θ x
  · exact (h.parents i hi).elim
  · rfl
  change History.retarget t (r'.rule k z) (L.word b k x z) =
    History.retarget t (r.rule k z) (L.word b k x z)
  rw [hh k z hz hi]

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
