module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Section.Mark
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable

/-! The interiors of the tiles are dense in the chart. Closed
distance bounds therefore transfer from their indices to every
point of the represented open regions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Section

open Set Metric
open Refined.Cell (tile code index Resolves pack algebra anchor envelope)
open Refined.Refinement (live mem_live forget lift up)
open Refined.Valuation (Grid Strips)
open Refined.Boundary (band keep Slot Window)

variable {ι κ : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
    {V A B E F U : Set ℂ} {z c : ℂ} {D : ι → Set ℂ} {L : κ → Set ℂ}
    {S T X Y : Finset (Finset ι)} {i : Finset ι}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H} {a b r s u : ℝ} {n m : ℕ}

omit [DecidableEq ι] in
theorem dense (ho : ∀ i, IsOpen (D i)) : Dense (Cell.border D)ᶜ := by
  rw [Cell.border,compl_iUnion]
  refine dense_iInter_of_isOpen (fun _ => isClosed_frontier.isOpen_compl) ?_
  intro i
  apply interior_eq_empty_iff_dense_compl.mp
  rw [← frontier_compl]
  exact interior_frontier (ho i).isClosed_compl

namespace Mark

theorem extend (h : Mark V D S A) (w : Cell.Chart M V D)
    (hf : IsClosed F) (he : ∀ i ∈ S, tile V D i ⊆ F) : A ⊆ F := by
  intro z hz
  by_contra hn
  obtain ⟨v,⟨hv,ht⟩,ho⟩ := dense_iff_inter_open.mp (dense w.opened) _
    (h.resolves.opened.sdiff hf) ⟨z,hz,hn⟩
  have hi := (Cell.tile_mem (A := V) (S := code D v) w.opened).mpr
    ⟨h.resolves.inside hv,ho,rfl⟩
  exact ht (he _ ((h.mem hi).mpr hv) hi)

theorem disjoint (h : Mark V D S A) (k : Mark V D T B) (w : Cell.Chart M V D)
    (hd : Disjoint S T) : Disjoint A B := by
  refine disjoint_left.mpr fun _ hz => h.extend w k.resolves.opened.isClosed_compl
    (fun i hi _ hv hb => Finset.disjoint_left.mp hd hi ((k.mem hv).mpr hb)) hz

theorem closed_pair {P : ℂ → ℂ → Prop} (h : Mark V D S A) (k : Mark V D T B)
    (w : Cell.Chart M V D) (hp : ∀ z, IsClosed {y | P y z}) (hq : ∀ y, IsClosed {z | P y z})
    (he : ∀ i ∈ S, ∀ j ∈ T, ∀ y ∈ tile V D i, ∀ z ∈ tile V D j, P y z) :
    ∀ y ∈ A, ∀ z ∈ B, P y z := by
  intro y hy z hz
  refine h.extend w (hp z) (fun i hi v hv => ?_) hy
  exact k.extend w (hq v) (fun j hj u hu => he _ hi _ hj v hv u hu) hz

theorem near (h : Mark V D S A) (k : Mark V D T B) (w : Cell.Chart M V D)
    (he : ∀ i ∈ S, ∀ j ∈ T, ∀ y ∈ tile V D i, ∀ z ∈ tile V D j, dist y z ≤ r) :
    ∀ y ∈ A, ∀ z ∈ B, dist y z ≤ r :=
  closed_pair (P := fun y z => dist y z ≤ r) h k w
    (fun _ => isClosed_le (continuous_id.dist continuous_const) continuous_const)
    (fun _ => isClosed_le (continuous_const.dist continuous_id) continuous_const) he

theorem far (h : Mark V D S A) (k : Mark V D T B) (w : Cell.Chart M V D)
    (he : ∀ i ∈ S, ∀ j ∈ T, Cell.apart (tile V D) r i j) :
    ∀ y ∈ A, ∀ z ∈ B, r ≤ dist y z :=
  closed_pair (P := fun y z => r ≤ dist y z) h k w
    (fun _ => isClosed_le continuous_const (continuous_id.dist continuous_const))
    (fun _ => isClosed_le continuous_const (continuous_const.dist continuous_id))
    (fun i hi j hj _ hv _ hu => ((he i hi j hj).2 _ hv _ hu).le)

end Mark

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Section
