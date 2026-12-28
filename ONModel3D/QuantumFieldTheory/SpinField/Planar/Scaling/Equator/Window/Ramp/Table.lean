module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Entropy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Ramp.Definition
import Mathlib.Tactic.Ring

/-! A white reading is labelled by its site and its precision.
Entropies are centered by the entropy of each independent noise. Once
a spin is known, its own noisy reading therefore has zero increment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy Finset
open Stress.Fixed.Construction.Displacement.Report

/-- The left summand is reserved for exact spins. -/
abbrev Label := Site ⊕ (Site × ℝ)

def truth (P : Finset Site) : Finset Label := P.image Sum.inl

def sites (D : Finset Label) : Finset Site := D.image (Sum.elim id Prod.fst)

structure Panel where
  support : Finset Site
  weight : Site → ℝ

def Panel.read (Y : Panel) : Finset Label :=
  Y.support.image fun i => Sum.inr (i, Y.weight i)

def Panel.Fits (Y : Panel) (U : Finset Site) (M : ℝ) : Prop :=
  Y.support ⊆ U ∧ ∀ i ∈ Y.support, Y.weight i ∈ Set.Icc 0 M

/-- A single entropy function is used for all subcollections. -/
structure Table (ν : ProbabilityMeasure (SpinConfiguration 2)) where
  H : Finset Label → ℝ
  ssa : Submodular H
  marginal : ∀ P, H (truth P) = Layer.marginalEntropy ν P
  noise : ∀ (B : Finset Label) (i : Site) (v : ℝ),
    Sum.inl i ∈ B → H (insert (Sum.inr (i, v)) B) = H B

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {P Q : Finset Site} {L R : Panel}

@[simp] theorem truth_union (P Q : Finset Site) : truth (P ∪ Q) = truth P ∪ truth Q :=
  image_union _ _

@[simp] theorem mem_truth (i : Site) (P : Finset Site) :
    (Sum.inl i : Label) ∈ truth P ↔ i ∈ P := by simp [truth]

@[simp] theorem sites_truth (P : Finset Site) : sites (truth P) = P := by
  simp [sites, truth, image_image, Function.comp_def]

@[simp] theorem sites_read (Y : Panel) : sites Y.read = Y.support := by
  simp [sites, Panel.read, image_image, Function.comp_def]

@[simp] theorem sites_union (D E : Finset Label) : sites (D ∪ E) = sites D ∪ sites E :=
  image_union _ _

theorem truth_disjoint (h : Disjoint P Q) : Disjoint (truth P) (truth Q) := by
  simpa [truth, disjoint_left] using h

theorem read_disjoint (h : Disjoint L.support R.support) : Disjoint L.read R.read := by
  rw [disjoint_left]
  intro i hi hj
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
  obtain ⟨y, hy, he⟩ := mem_image.mp hj
  exact disjoint_left.mp h hx ((Prod.mk.inj (Sum.inr.inj he)).1 ▸ hy)

@[simp] theorem truth_read (P : Finset Site) (Y : Panel) :
    Disjoint (truth P) Y.read := by simp [disjoint_left, truth, Panel.read]

namespace Table

variable (T : Table ν)

/-- Revealing any finite number of channels over already known spins
adds only their subtracted noise entropy. -/
theorem known {B D : Finset Label} (h : ∀ i ∈ sites D, Sum.inl i ∈ B) :
    T.H (B ∪ D) = T.H B := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert x D hx ih =>
    have hk : Sum.inl (Sum.elim id Prod.fst x) ∈ B :=
      h _ (mem_image_of_mem _ (mem_insert_self _ _))
    have he := ih (fun i hi => h _ (image_mono (Sum.elim id Prod.fst) (subset_insert x D) hi))
    rw [union_insert]
    cases x with
    | inl i =>
      exact (congrArg T.H (insert_eq_of_mem (mem_union_left D (show Sum.inl i ∈ B from hk)))).trans he
    | inr iv =>
      exact (T.noise (B ∪ D) iv.1 iv.2 (mem_union_left D hk)).trans he

theorem private_channels (A : Finset Label) {B D : Finset Label}
    (h : ∀ i ∈ sites D, Sum.inl i ∈ B) : cmi T.H A B D = 0 := by
  rw [cmi, T.known h, T.known (fun i hi => mem_union_right A (h i hi))]
  ring

theorem exact_cost (P Q J : Finset Site) :
    cmi T.H (truth P) (truth J) (truth Q) = Layer.cmi ν J P Q := by
  unfold cmi Layer.cmi
  simp only [← truth_union, T.marginal]
  rw [union_comm P J]
  ring

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp
end
