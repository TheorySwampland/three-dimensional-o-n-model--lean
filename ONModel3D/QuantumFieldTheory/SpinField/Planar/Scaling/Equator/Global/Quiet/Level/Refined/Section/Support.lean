module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Section.Mark
import Mathlib.Tactic.Linarith

/-! Only the original edge, the chart edge and a bounded number
of circular levels of the two strip systems are needed to describe
a conditioned reading. Extra boundaries of the common partition
play no role in this list. -/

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

def Axis (c : ℂ) : Prop := c = 0 ∨ c = 6 ∨ c = 6*Complex.I

def Allowed (a b : ℝ) (i : ℂ × ℝ) : Prop :=
  Axis i.1 ∧ 0 < i.2 ∧ ∃ k : ℕ, i.2 = k*a ∨ i.2 = k*b

def Support (V E : Set ℂ) (a b : ℝ) (n : ℕ) (A : Set ℂ) : Prop :=
  ∃ K : Finset (ℂ × ℝ), K.card ≤ n ∧ (∀ i ∈ K, Allowed a b i) ∧
    frontier A ⊆ (frontier V ∪ frontier E) ∪ ⋃ i ∈ K, sphere i.1 i.2

namespace Support

theorem raw (h : frontier A ⊆ frontier V ∪ frontier E) : Support V E a b 0 A :=
  ⟨∅,le_rfl,fun _ hi => (Finset.notMem_empty _ hi).elim,h.trans subset_union_left⟩

theorem more (h : Support V E a b n A) (h₁ : n ≤ m) : Support V E a b m A := by
  obtain ⟨K,hk,ha,hf⟩ := h
  exact ⟨K,hk.trans h₁,ha,hf⟩

theorem combine (h : Support V E a b n A) (k : Support V E a b m B)
    (he : frontier F ⊆ frontier A ∪ frontier B) : Support V E a b (n+m) F := by
  classical
  obtain ⟨K,hk,ho,hu⟩ := h
  obtain ⟨L,hl,hi,hv⟩ := k
  refine ⟨K ∪ L,(Finset.card_union_le ..).trans (Nat.add_le_add hk hl),?_,?_⟩
  · intro i h
    exact (Finset.mem_union.mp h).elim (ho _) (hi _)
  intro z hz
  rcases he hz with h|h
  · rcases hu h with g|g
    · exact .inl g
    obtain ⟨i,ht,hz⟩ := mem_iUnion₂.mp g
    exact .inr (mem_iUnion₂.mpr ⟨i,Finset.mem_union.mpr (.inl ht),hz⟩)
  rcases hv h with g|g
  · exact .inl g
  obtain ⟨i,ht,hz⟩ := mem_iUnion₂.mp g
  exact .inr (mem_iUnion₂.mpr ⟨i,Finset.mem_union.mpr (.inr ht),hz⟩)

theorem inter (h : Support V E a b n A) (k : Support V E a b m B) :
    Support V E a b (n+m) (A ∩ B) :=
  h.combine k ((frontier_inter_subset ..).trans
    (union_subset_union inter_subset_left inter_subset_right))

theorem union (h : Support V E a b n A) (k : Support V E a b m B) :
    Support V E a b (n+m) (A ∪ B) :=
  h.combine k ((frontier_union_subset ..).trans
    (union_subset_union inter_subset_left inter_subset_right))

theorem sdiff (h : Support V E a b n A) (k : Support V E a b m B) :
    Support V E a b (n+m) (A \ closure B) := by
  apply h.combine k
  rw [show A \ closure B = A ∩ (closure B)ᶜ from rfl]
  refine (frontier_inter_subset ..).trans (union_subset_union inter_subset_left ?_)
  rw [frontier_compl]
  exact inter_subset_right.trans frontier_closure_subset

theorem clip (hc : Axis c) (hs : 0 < s) (hd : s = a ∨ s = b) (k : ℕ) :
    Support V E a b 1 (V ∩ ball c (k*s)) := by
  classical
  by_cases hk : k = 0
  · subst k
    refine more (n := 0) (raw ?_) (by decide)
    simp
  have hp : 0 < (k:ℝ)*s := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)) hs
  refine ⟨{(c,k*s)},by simp,?_,?_⟩
  · intro i hi
    obtain rfl := Finset.mem_singleton.mp hi
    refine ⟨hc,hp,k,?_⟩
    rcases hd with rfl|rfl
    · exact .inl rfl
    exact .inr rfl
  intro z hz
  rcases frontier_inter_subset _ _ hz with hu|hu
  · exact .inl (.inl hu.1)
  exact .inr (mem_iUnion₂.mpr ⟨(c,k*s),Finset.mem_singleton_self _,frontier_ball c hp.ne' ▸ hu.2⟩)

end Support

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Section
