module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.End
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Pin

/-! # Disjoint subcells of a single tile -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.White

open MeasureTheory Filter Finset StatisticalMechanics Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root
open Scaling.Equator.Window
open scoped ENNReal Classical

variable {I : Type}

def signal (C : I → Finset Site) (w : I → ℝ) (u : I × Fin 2) (σ : SpinConfiguration 2) :=
  (Real.sqrt (C u.1).card)⁻¹ * ∑ x ∈ C u.1, w u.1 * (σ x).val u.2

structure Test (ν : Grid.Law) (M d : ℝ) (c : Site) (L : ℕ) (v : Site)
    [Fintype I] (C : I → Finset Site) (A B : Finset I) (w : I → ℝ)
    (Y : Bool → Ramp.Panel) : Prop where
  split : A ∪ B = univ
  separate : Disjoint A B
  cells : Pairwise fun i j => Disjoint (C i) (C j)
  cover : ∀ i, C i ⊆ Block.ball c L v 3
  small : ∀ i, ∀ x ∈ C i, ∀ z ∈ C i, ‖x-z‖ ≤ d * Block.width L
  inner : ∀ i ∈ A, C i ⊆ Block.centralBox c L v
  outer : ∀ i ∈ B, C i ⊆ Block.distantBox c L v
  positive : ∀ i, 0 < w i
  bound : ∀ i, w i ^ 2 ≤ M / boxSum ν (Block.width L)
  support : ∀ e : Bool, (Y e).support = (if e then B else A).biUnion C
  weight : ∀ e : Bool, ∀ i ∈ (if e then B else A), ∀ x ∈ C i,
    (Y e).weight x / boxSum ν (Block.width L) = w i ^ 2

variable (C : I → Finset Site) (A B : Finset I) (w : I → ℝ)

abbrev Row := Σ i : ↥A, ↥(C i.val)

def site (p : Row C A) := p.2.val

def amp (p : Row C A) := w p.1.val

def point := Pulse.pointReading (site C A) (amp C A w)

abbrev Coordinate := Row C A ⊕ Row C B

def position : Coordinate C A B → Site := Sum.elim (site C A) (site C B)

def label : Coordinate C A B → I := Sum.elim (fun k => k.1.val) (fun k => k.1.val)

def amplitude (k : Coordinate C A B) := w (label C A B k)

def both := Pulse.pointReading (position C A B) (amplitude C A B w)

theorem position_mem (k : Coordinate C A B) : position C A B k ∈ C (label C A B k) := by
  rcases k with k | k <;> exact k.2.property

theorem continuous_signal (u : I × Fin 2) : Continuous (signal C w u) :=
  continuous_const.mul (continuous_finsetSum _ fun x _ =>
    Pulse.continuous_pointReading (fun _ : Unit => x) (fun _ => w u.1) ((),u.2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.White
end
