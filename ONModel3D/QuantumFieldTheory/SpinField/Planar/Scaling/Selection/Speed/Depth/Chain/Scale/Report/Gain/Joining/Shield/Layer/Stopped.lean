module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Experiment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Read

/-! At a positive distance above the stopping cut the prefix and
first cost report have no raw pins. They factor through the letter
projection on the cut and the full private rows above it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset
open Raw (Draw Evidence Probe Weight)
open Frontier.Letter.Physical (daughter extract common feed stopped)
open Experiment (Layout)
open Recovery.Letter (Word)
open scoped Classical

variable {B U : Type} {m : ℕ} {L : Layout m} {b : U → B}
    {x y : Draw L.region (L.State B U)} {i j : L.Index}
    {z : ↥L.nodes}


open Sensor (board parent pins children label cell pixel)
open History (Stage grade Disclosure)

variable {σ : Sensor L} {s : List (Stage (Word B m × U))}
    {T : Type} {t : T}
open Issue (one source)
open StatisticalMechanics

open Frontier.Letter.Physical (Closed reads daughter_level)
namespace Spot

variable {n a : ℕ}

theorem closed (q : Spot L n) : Closed q.tree :=
  fun z hz d => q.close (.inr z) hz (mem_image.mpr ⟨d,mem_univ _,rfl⟩)

structure Above (q : Spot L n) (a : ℕ) : Prop where
  mothers : ∀ j ∈ q.mothers, a < L.level j
  middle : ∀ j ∈ q.middle, a ≤ L.level j

variable {q : Spot L s.length}

theorem Above.parents (h : q.Above a) {u} (hu : u ∈ q.past) :
    ∃ z g, u = .inr (z,g) := by
  have hi := h.mothers _ (q.previous u hu)
  rcases u with p|⟨z,g⟩
  · exact (Nat.not_lt_zero _ hi).elim
  exact ⟨z,g,rfl⟩

variable [Fintype B] [Fintype U] [MeasurableSpace B] [MeasurableSpace U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U]
    {w : Weight L.region (L.State B U)}

theorem Above.no_pins (h : q.Above a) :
    (q.probe σ b s w).fixed.pins = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  rcases mem_union.mp hv with hv|hv
  · obtain ⟨j,hj,hv⟩ := mem_biUnion.mp hv
    obtain ⟨z,g,rfl⟩ := h.parents hj
    exact notMem_empty _ hv
  exact notMem_empty _ hv

theorem Above.reads (h : q.Above a) :
    reads b q.tree a (q.probe σ b s w).fixed.represent.choose := by
  intro u v ha ht
  have eq (j : L.Index) (hj : j ∈ q.tree) (he : a ≤ L.level j) :
      extract b u j = extract b v j := by
    rcases he.eq_or_lt with he|he
    · exact ha _ hj he.symm
    exact common (ht _ hj he)
  have first (j : L.Index) (hj : j ∈ q.mothers) := ht j (q.contains hj) (h.mothers _ hj)
  have parent_eq (z : ↥L.nodes) (hz : Sum.inr z ∈ q.mothers) :
      parent b z u = parent b z v := by
    refine Prod.ext (funext fun d => eq (daughter L z d)
      (q.closed z (q.contains hz) d) ?_) (first _ hz)
    have hu := h.mothers _ hz
    have he := daughter_level z d
    omega
  apply (q.probe σ b s w).fixed.represent.choose_spec.2
  refine ⟨⟨funext fun j => common (first _ j.property),?_⟩,
    funext fun j => (eq _ (q.lower j.property) (h.middle _ j.property)).symm⟩
  intro j hj
  obtain ⟨z,g,rfl⟩ := h.parents hj
  have hz := q.previous _ hj
  cases g with
  | none => exact (common (first _ hz)).symm
  | some g => exact congrArg (grade s g) (parent_eq _ hz).symm

end Spot

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
