module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Private.Volume

/-! The site names of outer cells are arbitrary. Only boxes contained in
the central chart have to use the standard child map. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter MeasureTheory Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (child)
open Growth.Private (Volume)
open Joining.Shield.Frontier (Ordered)
open scoped Classical Topology

variable {B U : Type} [Fintype B] [Fintype U] {m i N : ℕ}

structure Layout (m : ℕ) where
  region : Finset Site
  leaf : Finset Site
  nodes : Finset (ℕ × Site)
  base : ∀ z, (0,z) ∈ nodes ↔ z ∈ leaf
  down : ℕ → Site → ↥(box m) → Site
  closed : ∀ i z, (i+1,z) ∈ nodes → ∀ d, (i,down i z d) ∈ nodes

namespace Layout

variable (L : Layout m)

abbrev Index := (↥L.leaf × ↥(box m)) ⊕ ↥L.nodes

abbrev letter (B U : Type) : L.Index → Type
  | .inl _ => B
  | .inr _ => U

instance finite (j : L.Index) : Fintype (L.letter B U j) := by
  cases j
  · exact inferInstanceAs (Fintype B)
  · exact inferInstanceAs (Fintype U)

instance inhabited [Nonempty B] [Nonempty U] (j : L.Index) : Nonempty (L.letter B U j) := by
  cases j
  · exact inferInstanceAs (Nonempty B)
  · exact inferInstanceAs (Nonempty U)

instance measurable [MeasurableSpace B] [MeasurableSpace U]
    (j : L.Index) : MeasurableSpace (L.letter B U j) := by
  cases j
  · exact inferInstanceAs (MeasurableSpace B)
  · exact inferInstanceAs (MeasurableSpace U)

instance singleton [MeasurableSpace B] [MeasurableSpace U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U]
    (j : L.Index) : MeasurableSingletonClass (L.letter B U j) := by
  cases j
  · exact inferInstanceAs (MeasurableSingletonClass B)
  · exact inferInstanceAs (MeasurableSingletonClass U)

abbrev State (B U : Type) := ∀ j, L.letter B U j

def level : L.Index → ℕ
  | .inl _ => 0
  | .inr z => z.val.1 + 1

def input [Nonempty B] (x : L.State B U) (z : Site) : Word B m :=
  if h : z ∈ L.leaf then fun d => x (.inl (⟨z,h⟩,d)) else Classical.ofNonempty

def atom [Nonempty U] (i : ℕ) (x : L.State B U) (z : Site) : U :=
  if h : (i,z) ∈ L.nodes then x (.inr ⟨(i,z),h⟩) else Classical.ofNonempty

def word [Nonempty U] (b : U → B) (i : ℕ) (x : L.State B U) (z : Site) : Word B m :=
  fun d => b (L.atom i x (L.down i z d))

def Around (i N : ℕ) : Prop := ∀ z ∈ box N,
  (i+1,z) ∈ L.nodes ∧ ∀ d, L.down i z d = child m z d

omit [Fintype B] [Fintype U] in
theorem input_eq [Nonempty B] (x : L.State B U) {z : Site} (hz : z ∈ L.leaf) :
    L.input x z = fun d => x (.inl (⟨z,hz⟩,d)) := dite_eq_left hz

omit [Fintype B] [Fintype U] in
theorem atom_eq [Nonempty U] (x : L.State B U) {z : Site} (hz : (i,z) ∈ L.nodes) :
    L.atom i x z = x (.inr ⟨(i,z),hz⟩) := dite_eq_left hz

end Layout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
