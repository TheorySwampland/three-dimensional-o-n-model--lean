module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Reverse

/-! Insert the missing part of the base in a thin buffer, and assign the exterior of the lens to the increasing layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open Strong.Opening (chain flip)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {x : H}
open MeasureTheory Filter
open Latitude (widths)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Pencil (base top fee clip)

variable {G : Ground H} {a b d r B : ℝ}
    {M : Set ℂ → VonNeumannAlgebra H} {P Q Z : Set ℂ} {s : ℝ}

structure Rung (M : Set ℂ → VonNeumannAlgebra H) (a s : ℝ) (P Q Z : Set ℂ) : Prop where
  condition : IsOpen P
  upper : IsOpen Q
  receiver : IsOpen Z
  rim : Cell.Seam M (frontier P)
  left : P ⊆ Pencil.wide a s
  change : Q \ P ⊆ Pencil.left a s \ top a s
  right : Z ⊆ top a s \ Pencil.left a s
  apart : Disjoint P Z

def stock (a s : ℝ) (P : Set ℂ) := P ∪ Pencil.base a s

def floor (a s : ℝ) (P : Set ℂ) := stock a s P ∩ top a s

def ceiling (a s : ℝ) (P Z : Set ℂ) := floor a s P ∪ Z

theorem inner (a s : ℝ) : Pencil.base a s ⊆ top a s := by
  rw [← Pencil.common]
  exact inter_subset_right

theorem outer (a s : ℝ) : Pencil.base a s ⊆ Pencil.left a s := inter_subset_left

theorem base_floor (a s : ℝ) (P : Set ℂ) : Pencil.base a s ⊆ Stack.floor a s P :=
  subset_inter subset_union_right (inner a s)

theorem Rung.ceiling (h : Rung M a s P Q Z) : Stack.ceiling a s P Z ⊆ top a s :=
  union_subset inter_subset_right (h.right.trans sdiff_subset)

theorem outside_clip (a s : ℝ) : Disjoint (top a s) (clip a s) := by
  apply disjoint_left.mpr
  intro z hz ht
  exact ht.2 (subset_closure (by rw [← Pencil.common]; exact ⟨ht.1,hz⟩))

theorem Rung.panel (h : Rung M a s P Q Z) (hl : Bornology.IsBounded (Pencil.left a s))
    (hr : Bornology.IsBounded (top a s)) :
    Panel (frontier (stock a s P) ∪ frontier (Pencil.base a s))
      P Q (stock a s P) Z (floor a s P) (Stack.ceiling a s P Z) (clip a s) := by
  have hi := h.condition.union (Pencil.base_open a s)
  have ht := Pencil.top_open a s
  have hq : stock a s P ⊆ Pencil.left a s ∪ top a s :=
    union_subset (by rw [Pencil.unites]; exact h.left) ((outer a s).trans subset_union_left)
  have hu : Disjoint (stock a s P) Z :=
    disjoint_union_left.mpr ⟨h.apart,disjoint_left.mpr fun _ hz hw =>
      (h.right hw).2 (outer a s hz)⟩
  have hw : Q ⊆ P ∪ Pencil.left a s := by
    intro z hz
    by_cases hp : z ∈ P
    · exact .inl hp
    exact .inr (h.change ⟨hz,hp⟩).1
  refine ⟨h.upper,hi,h.receiver,(hi.inter ht).union h.receiver,
    (show IsOpen (Pencil.left a s) from Pencil.cap_open _ _ _).sdiff isClosed_closure,
    (((hl.union hr).subset (show P ⊆ _ from subset_union_left.trans hq)).union hl).subset hw,
    (hl.union hr).subset hq,hr.subset (h.right.trans sdiff_subset),hr.subset h.ceiling,
    hl.subset sdiff_subset,subset_union_left,subset_union_left,
    (outside_clip a s).mono_left h.ceiling,hu,
    (outside_clip a s).symm.mono_right (h.right.trans sdiff_subset),
    inter_subset_left,subset_union_right,?_,?_,subset_union_left⟩
  · intro z hz
    by_cases he : z ∈ top a s
    · exact .inl (.inl ⟨hz.1,he⟩)
    exact .inr ⟨(hq hz.1).resolve_right he,fun hc =>
      hz.2 (.inr ⟨hc,fun h => he (inner a s (interior_subset h))⟩)⟩
  intro z hz
  by_cases hp : z ∈ P
  · exact .inl (.inl hp)
  have hc := h.change ⟨hz.1,hp⟩
  exact .inr ⟨hc.1,fun hh =>
    hz.2 (.inr ⟨hh,fun h => hc.2 (inner a s (interior_subset h))⟩)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
