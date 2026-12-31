module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Fence

/-! Slice a collection of disjoint subtrees at separately chosen
levels. The cutoff one level before the last measured atom lets
the measured atom retain all its private data. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Physical

variable {T : Type} {m : ℕ} {L : Experiment.Layout m}

theorem daughter_level (z : ↥L.nodes) (d : ↥(box m)) :
    L.level (daughter L z d) + 1 = L.level (.inr z) := by
  rcases z with ⟨⟨_|i,x⟩,hz⟩ <;> rfl

structure Slice (L : Experiment.Layout m) (J : Finset T) where
  marks : T → Finset L.Index
  cut : T → ℕ
  closed : ∀ i ∈ J, Closed (marks i)
  separate : (J : Set T).Pairwise (fun i j => Disjoint (marks i) (marks j))

namespace Slice

variable {J : Finset T} (F : Slice L J)

def before := J.biUnion fun i => (F.marks i).filter fun x => L.level x ≤ F.cut i

def bottom := J.biUnion fun i => (F.marks i).filter fun x => L.level x = F.cut i

def after := J.biUnion fun i => (F.marks i).filter fun x => F.cut i < L.level x

theorem unique {x : L.Index} {i j : T} (hi : i ∈ J) (hj : j ∈ J)
    (h : x ∈ F.marks i) (g : x ∈ F.marks j) : i = j := by
  by_contra he
  exact disjoint_left.mp (F.separate hi hj he) h g

theorem prior : Closed F.before := by
  intro z hz d
  obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hz
  obtain ⟨hm,hc⟩ := mem_filter.mp hz
  have := daughter_level (L := L) z d
  exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨F.closed i hi z hm d,by omega⟩⟩

theorem included : F.bottom ⊆ F.before := by
  intro x hx
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp hx
  obtain ⟨hm,hc⟩ := mem_filter.mp h
  exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hm,hc.le⟩⟩

theorem apart : Disjoint F.before F.after := by
  refine disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp hx
  obtain ⟨j,hj,g⟩ := mem_biUnion.mp hy
  obtain ⟨hm,hc⟩ := mem_filter.mp h
  obtain ⟨hn,hd⟩ := mem_filter.mp g
  cases F.unique hi hj hm hn
  exact not_lt.mpr hc hd

theorem partition : Partition F.bottom F.before F.after where
  closed := F.prior
  stops := F.included
  apart := F.apart
  parents x hx := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact (Nat.not_lt_zero (F.cut i)) (mem_filter.mp hi).2
  children z hz d := by
    obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hz
    obtain ⟨hm,hc⟩ := mem_filter.mp hz
    have := daughter_level (L := L) z d
    have hh := F.closed i hi z hm d
    rcases le_or_gt (L.level (daughter L z d)) (F.cut i) with he|he
    · exact mem_union_left _ (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hh,by omega⟩⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hh,he⟩⟩)

theorem extend {P : Finset L.Index} (hp : Closed P) (hd : Disjoint P F.after) :
    Partition F.bottom (F.before ∪ P) F.after where
  closed z hz d := by
    rcases mem_union.mp hz with h|h
    · exact mem_union_left _ (F.prior z h d)
    exact mem_union_right _ (hp z h d)
  stops := F.included.trans subset_union_left
  apart := disjoint_union_left.mpr ⟨F.apart,hd⟩
  parents := F.partition.parents
  children := F.partition.children

end Slice

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
