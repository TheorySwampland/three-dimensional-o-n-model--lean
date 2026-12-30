module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Transverse.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Index

/-! The nested arcs and all cells of a common circular partition
satisfy the finite boundary hypothesis, as does any union of these
cells used as the conditioning algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Transverse

open Set Metric
open scoped Topology ComplexConjugate

variable {N S T : Set ℂ} {p q c x y z u v : ℂ} {r s t d ρ ε C : ℝ}

open Refined.Cell (tile pack refineWith)
open Physical (core hull arc)
open UniqueCFT.Geometry (angleWidth)

variable {ι : Type*} {A : Set ℂ} {D : ι → Set ℂ} {κ : ℝ}

theorem Circles.facing {F : Set ℂ} (hf : Physical.Facing F A) (ho : IsOpen A)
    (hi : A ⊆ S) (hc : S ⊆ F) (hs : Circles (frontier S)) : Circles (frontier A) := by
  obtain ⟨p,q,s,hp,h⟩ := hf
  refine (hs.union ((Circles.sphere p hp).union (Circles.sphere q hp))).mono ?_
  intro z hz
  by_cases he : z ∈ S
  · exact .inr (h _ (hc he) hz.1 (by rw [← ho.interior_eq]; exact hz.2))
  exact .inl ⟨closure_mono hi hz.1,fun hn => he (interior_subset hn)⟩

theorem Circles.arc (hκ : κ ∈ Ioo (1:ℝ) 2) (a b : ℝ) :
    Circles (frontier (arc a b κ)) :=
  Circles.facing (Physical.facing (Physical.gap_one hκ) 0 (20*angleWidth) a b)
    ((Physical.arc_nested a b).opened hκ) (Cell.arc_inside ..) (Cell.ring_cover hκ)
    ((Circles.ball 0 (Physical.hull_pos hκ)).frontier_inter
      (Circles.ball 0 (Physical.core_pos hκ)).outside)

theorem Circles.refinement (hd : ∀ i, Circles (frontier (D i))) (S : Set ℂ) (hr : 0 < r) :
    ∀ j, Circles (frontier (refineWith D S r j)) := by
  rintro (i|z)
  · exact hd i
  · exact Circles.ball z.val (half_pos hr)

variable [DecidableEq ι] [Fintype ι]

theorem Circles.tile (ha : Circles (frontier A)) (hd : ∀ i, Circles (frontier (D i)))
    (I : Finset ι) : Circles (frontier (Cell.tile A D I)) := by
  refine ha.frontier_inter (Circles.frontier_all ?_)
  intro i
  split
  · exact hd i
  exact (hd i).outside

theorem Circles.condition (ha : Circles (frontier A)) (hd : ∀ i, Circles (frontier (D i)))
    (I : Finset (Finset ι)) : Circles (frontier (pack (Cell.tile A D) I)) :=
  Circles.frontier_pack (Circles.tile ha hd) I

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H}

theorem from_chart (h : Cell.Chart M A D) (ha : Circles (frontier A))
    (hd : ∀ i, Circles (frontier (D i))) (I : Finset (Finset ι)) (c : ℂ) (hr : 0 < r) :
    let N := pack (Cell.tile A D) I
    M (interior (closure N)) = Cell.algebra M A D I ∧
      Nonempty (Crossing (interior (closure N)) c r) := by
  have p := Cell.pieces h.open_base h.bounded h.opened
  exact regularize h.net (isOpen_iUnion fun i => isOpen_iUnion fun _ => p.opened i)
    ((Bornology.isBounded_biUnion_finset I).mpr fun i _ => p.bounded i)
    (Circles.condition ha hd I) c hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Transverse
