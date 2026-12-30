module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Valuation.Rule
public import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! In a common chart the two sides of an edge are complementary
sets of atoms. Their symmetric combination cancels contributions
from the full chart as well as constants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Valuation

open Finset

variable {ι : Type*} [DecidableEq ι] {S U W : Finset ι} {i j k l : ι}
    {f g : Finset ι → ℝ}

variable [Fintype ι] {A B : Finset ι}

/-- The fourth part of a partition into U, A, B and their remainder. -/
def rest (U A B : Finset ι) := (U ∪ A ∪ B)ᶜ

theorem complement_cut (hu : Disjoint U A) (hv : Disjoint U B) (ha : Disjoint A B) :
    rest U A B ∪ A = (U ∪ B)ᶜ ∧ rest U A B ∪ B = (U ∪ A)ᶜ ∧
      rest U A B ∪ A ∪ B = Uᶜ := by
  refine ⟨?_,?_,?_⟩ <;> ext i <;>
    have h₁ : i ∈ U → i ∈ A → False := fun hi => disjoint_left.mp hu hi <;>
    have h₂ : i ∈ U → i ∈ B → False := fun hi => disjoint_left.mp hv hi <;>
    have h₃ : i ∈ A → i ∈ B → False := fun hi => disjoint_left.mp ha hi <;>
    simp only [rest,mem_union,mem_compl] <;> tauto

theorem rest_left (U A B : Finset ι) : Disjoint (rest U A B) A :=
  disjoint_left.mpr fun _ h hi => (mem_compl.mp h) (mem_union_left _ (mem_union_right _ hi))

theorem rest_right (U A B : Finset ι) : Disjoint (rest U A B) B :=
  disjoint_left.mpr fun _ h hi => (mem_compl.mp h) (mem_union_right _ hi)

theorem rest_cut {test : ι → ι → Prop} (h : Cut test (fun _ => True) U A B) :
    Cut test (fun _ => True) (rest U A B) A B :=
  ⟨trivial,rest_left ..,rest_right ..,h.apart⟩

omit [Fintype ι] in
theorem four_sub (f g : Finset ι → ℝ) (U A B : Finset ι) :
    four (f-g) U A B = four f U A B - four g U A B := by
  simp only [four,Pi.sub_apply]
  ring

def edge (f : Finset ι → ℝ) (S : Finset ι) := four f ∅ S Sᶜ

theorem edge_eq (f : Finset ι → ℝ) (S : Finset ι) :
    edge f S = f S + f Sᶜ - f ∅ - f univ := by
  simp [edge,four]

theorem edge_sub (f g : Finset ι → ℝ) :
    edge (f-g) = edge f - edge g := by
  funext S
  exact four_sub f g ∅ S Sᶜ

theorem four_edge (f : Finset ι → ℝ)
    (hu : Disjoint U A) (hv : Disjoint U B) (ha : Disjoint A B) :
    four (edge f) U A B = four f U A B + four f (rest U A B) A B := by
  obtain ⟨h₁,h₂,h₃⟩ := complement_cut hu hv ha
  simp only [four,edge_eq]
  rw [h₃,h₁,h₂]
  unfold rest
  ring

/-- For U the annulus, A the core and B the rest of the chart. -/
theorem shell_edge (f : Finset ι → ℝ) (hu : Disjoint U A) :
    edge f A + edge f (U ∪ A) - edge f U =
      four f U A (U ∪ A)ᶜ + four f ∅ A (U ∪ A)ᶜ := by
  have he : U ∪ (U ∪ A)ᶜ = Aᶜ := by
    ext i
    have h : i ∈ U → i ∈ A → False := fun hi => disjoint_left.mp hu hi
    simp only [mem_union,mem_compl]
    tauto
  have hd : A ∪ (U ∪ A)ᶜ = Uᶜ := by
    ext i
    have h : i ∈ U → i ∈ A → False := fun hi => disjoint_left.mp hu hi
    simp only [mem_union,mem_compl]
    tauto
  rw [edge_eq,edge_eq,edge_eq,four,four,he,empty_union,empty_union,hd,union_compl]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Valuation
