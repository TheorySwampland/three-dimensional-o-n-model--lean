module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Issue
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Parcel

/-! Describe one task by its mother cells, their descendants and
the issues already available in the local prefix. The raw collar
is computed from the union of the spin cells. -/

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

structure Spot (L : Layout m) (n : ℕ) where
  home : Issue L n
  mothers : Finset L.Index
  past : Finset (Issue L n)
  middle : Finset L.Index
  tree : Finset L.Index
  raw : Finset Site
  root : source home ∈ mothers
  contains : mothers ⊆ tree
  lower : middle ⊆ tree
  previous : ∀ j ∈ past, source j ∈ mothers
  close : ∀ i ∈ tree, children L i ⊆ tree
  entry : ∀ i ∉ tree, ∀ j ∈ children L i, j ∈ tree → j ∈ mothers
  margin : neighborhood raw ⊆ L.region

namespace Spot

variable {n : ℕ}

def rim (q : Spot L n) := neighborhood q.raw \ q.raw

structure Fits (q : Spot L n) (σ : Sensor L) : Prop where
  below : ∀ i ∈ q.tree, pins σ i ⊆ q.raw
  above : ∀ i j, j ∈ pins σ i → j ∈ q.raw → i ∈ q.tree

variable (q : Spot L s.length) (σ : Sensor L) (b : U → B)

def known (σ : Sensor L) (b : U → B) (s : List (Stage (Word B m × U)))
    (q : Spot L s.length) : Evidence (L.State B U) where
  pins := q.past.biUnion fun j => pins σ (source j)
  code u v := stopped q.mothers b u = stopped q.mothers b v ∧
    ∀ j ∈ q.past, (one σ b s j).code u v
  equiv := ⟨fun _ => ⟨rfl,fun j _ => (one σ b s j).equiv.refl _⟩,
    fun h => ⟨h.1.symm,fun j hj => (one σ b s j).equiv.symm (h.2 j hj)⟩,
    fun h g => ⟨h.1.trans g.1,fun j hj =>
      (one σ b s j).equiv.trans (h.2 j hj) (g.2 j hj)⟩⟩

theorem remembers {j : Issue L s.length} (hj : j ∈ q.past) :
    (one σ b s j).Adds (q.known σ b s) := by
  refine ⟨?_,fun _ _ h => h.2 j hj⟩
  rw [Issue.one_pins]
  exact fun _ he => mem_biUnion.mpr ⟨j,hj,he⟩

theorem sees {j : L.Index} (hj : j ∈ q.mothers)
    (h : (q.known σ b s).same x y) : (board σ b).label j x y :=
  label.mpr (congrFun h.2.1 ⟨j,hj⟩)

theorem prior {D : Evidence (L.State B U)}
    (hl : ∀ u v, D.code u v → ∀ i ∈ q.mothers, extract b u i = extract b v i)
    (hp : ∀ j ∈ q.past, (one σ b s j).Adds D) : (q.known σ b s).Adds D := by
  constructor
  · intro i hi
    obtain ⟨j,hj,he⟩ := mem_biUnion.mp hi
    exact (hp j hj).1 (by rw [Issue.one_pins]; exact he)
  exact fun u v h => ⟨funext fun i => hl _ _ h _ i.property,fun j hj => (hp j hj).2 u v h⟩

theorem subtree (h : q.Fits σ) :
    Subtree (board σ b) q.raw q.tree (q.known σ b s) where
  child i _ he hi := q.close i hi he
  raw i _ he := ⟨fun hi => h.below i hi he,h.above i _ he⟩
  top i j he hi hj _ _ := q.sees σ b (q.entry i hi j he hj)

theorem support (h : q.Fits σ) :
    (q.known σ b s).Adds (total (L.letter B U) q.raw q.tree) := by
  apply q.prior σ b
  · exact fun _ _ he i hi => common (he i (q.contains hi))
  intro j hj
  have hi := q.contains (q.previous j hj)
  exact Issue.support hi (q.close _ hi) (h.below _ hi)

end Spot

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
