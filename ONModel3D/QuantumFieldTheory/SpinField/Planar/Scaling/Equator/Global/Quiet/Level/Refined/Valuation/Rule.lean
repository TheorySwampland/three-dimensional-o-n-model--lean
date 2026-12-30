module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Valuation.Pair
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A charge on two disjoint unions with a fixed common part.
The ordinary chain rule implies the change-of-endpoint identity,
since a pair of atoms can be added in either order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Valuation

open Finset

variable {ι : Type*} [DecidableEq ι] {S U W : Finset ι} {i j k l : ι}
    {f g : Finset ι → ℝ}

variable {test wide : ι → ι → Prop} {ok : Finset ι → Prop} {q : ι → ι → Finset ι → ℝ}

variable {A B : Finset ι} {C : Finset ι → Finset ι → Finset ι → ℝ}

structure Cut (test : ι → ι → Prop) (ok : Finset ι → Prop) (U A B : Finset ι) : Prop where
  valid : ok (U ∪ A ∪ B)
  left : Disjoint U A
  right : Disjoint U B
  apart : ∀ i ∈ A, ∀ j ∈ B, test i j

structure Rule (test : ι → ι → Prop) (ok : Finset ι → Prop)
    (C : Finset ι → Finset ι → Finset ι → ℝ) : Prop where
  sub : ∀ {U S}, ok S → U ⊆ S → ok U
  empty : ∀ {U B}, Cut test ok U ∅ B → C U ∅ B = 0
  swap : ∀ {U A B}, Cut test ok U A B → C U A B = C U B A
  add : ∀ {U A B i}, Cut test ok U (insert i A) B → i ∉ A →
    C U (insert i A) B = C U A B + C (U ∪ A) {i} B

theorem Cut.swap (h : Cut test ok U A B) (d : Separation test wide) :
    Cut test ok U B A := by
  refine ⟨?_,h.right,h.left,fun j hj i hi => d.flip (h.apart i hi j hj)⟩
  rw [union_assoc,union_comm B A,← union_assoc]
  exact h.valid

theorem Cut.restrict (h : Cut test ok U A B) (p : ∀ {U S}, ok S → U ⊆ S → ok U)
    {X Y : Finset ι} (hx : X ⊆ A) (hy : Y ⊆ B) : Cut test ok U X Y :=
  ⟨p h.valid (union_subset_union (union_subset_union Subset.rfl hx) hy),
    h.left.mono_right hx,h.right.mono_right hy,fun _ hi _ hj => h.apart _ (hx hi) _ (hy hj)⟩

theorem Cut.last (h : Cut test ok U (insert i A) B) (hi : i ∉ A) (d : Separation test wide) :
    Cut test ok (U ∪ A) {i} B := by
  have hv := h.valid
  rw [union_insert] at hv
  refine ⟨by simpa only [union_singleton] using hv,
    disjoint_singleton_right.mpr (by simp [(disjoint_insert_right.mp h.left).1,hi]),
    disjoint_union_left.mpr ⟨h.right,?_⟩,?_⟩
  · exact disjoint_left.mpr fun j hj hk =>
      d.different (h.apart j (mem_insert_of_mem hj) j hk) rfl
  · intro j hj k hk
    rw [mem_singleton.mp hj]
    exact h.apart i (mem_insert_self ..) k hk

theorem Cut.mono (h : Cut wide ok U A B) (d : Separation test wide) : Cut test ok U A B :=
  ⟨h.valid,h.left,h.right,fun i hi j hj => d.included (h.apart i hi j hj)⟩

theorem Cut.single (hs : ok (insert i (insert j U))) (hi : i ∉ U) (hj : j ∉ U)
    (e : test i j) : Cut test ok U {i} {j} := by
  refine ⟨by rw [union_singleton,union_singleton,insert_comm]; exact hs,
    disjoint_singleton_right.mpr hi,disjoint_singleton_right.mpr hj,?_⟩
  simpa only [mem_singleton,forall_eq] using e

def atom (C : Finset ι → Finset ι → Finset ι → ℝ) (i j : ι) (U : Finset ι) :=
  C U {i} {j}

theorem Rule.chain (h : Rule test ok C) (d : Separation test wide) : Chain test ok (atom C) := by
  refine ⟨h.sub,fun e hs hi hj => h.swap (Cut.single hs hi hj e),?_⟩
  intro U i j k h₁ h₂ hjk hs hi hj hk
  have hx : Cut test ok U (insert j {k}) {i} := by
    refine ⟨by rw [union_insert,union_singleton,union_singleton]; exact hs,
      by simp [hj,hk],disjoint_singleton_right.mpr hi,?_⟩
    simp only [mem_insert,mem_singleton,forall_eq]
    rintro u (rfl | rfl)
    · exact d.flip h₁
    · exact d.flip h₂
  have hy : Cut test ok U (insert k {j}) {i} := by rwa [pair_comm]
  have hx' := h.add hx (by simpa using hjk)
  have hy' := h.add hy (by simpa using hjk.symm)
  rw [h.swap (hx.restrict h.sub (subset_insert ..) Subset.rfl),
    h.swap (hx.last (by simpa using hjk) d),union_singleton] at hx'
  rw [h.swap (hy.restrict h.sub (subset_insert ..) Subset.rfl),
    h.swap (hy.last (by simpa using hjk.symm) d),union_singleton,pair_comm] at hy'
  unfold atom
  linarith only [hx',hy']

def four (f : Finset ι → ℝ) (U A B : Finset ι) : ℝ :=
  f (U ∪ A) + f (U ∪ B) - f U - f (U ∪ A ∪ B)

theorem four_zero (f : Finset ι → ℝ) (U B : Finset ι) : four f U ∅ B = 0 := by
  rw [four,union_empty]
  ring

theorem four_swap (f : Finset ι → ℝ) (U A B : Finset ι) : four f U A B = four f U B A := by
  rw [four,four,union_assoc,union_comm A B,← union_assoc,add_comm]

theorem four_add (f : Finset ι → ℝ) (U A B : Finset ι) (i : ι) :
    four f U (insert i A) B = four f U A B + four f (U ∪ A) {i} B := by
  simp only [four,union_insert,union_singleton]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Valuation
