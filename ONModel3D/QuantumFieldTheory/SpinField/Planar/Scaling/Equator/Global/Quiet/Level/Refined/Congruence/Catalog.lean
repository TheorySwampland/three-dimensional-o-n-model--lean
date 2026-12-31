module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Dyadic.Cost
import Mathlib.Tactic.Linarith

/-! A common list of admissible supporting circles for two strip
systems. A single window needs only finitely many of them, with a
bound independent of the density of either grid. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence

open Metric Set
open Refined.Cell (index Resolves)
open Refined.Valuation (Strips Grid)
open Refined.Section (Mark mark)
open Refined.Refinement (live)
open Refined.Boundary (Slot Window band keep)

variable {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}
    {K : Finset (ℂ × ℝ)} {L : Set (ℂ × ℝ)}
    {s R : ℝ} {V E A B : Set ℂ} {n m : ℕ}
    {S T : Finset (Finset ι)} {h : Strips (Finset ι)} {p : Grid (Finset ι)}

structure Catalog (s R : ℝ) (L : Set (ℂ × ℝ)) : Prop where
  room : ∀ i ∈ L, ‖i.1‖ ≤ R ∧ i.2 ≤ R
  radius : ∀ i ∈ L, s^4 ≤ i.2
  gap : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → s^4 ≤ dist i j

noncomputable def walls (K : Finset (ℂ × ℝ)) := ⋃ i ∈ K, sphere i.1 i.2

def Drawn (L : Set (ℂ × ℝ)) (n : ℕ) (A : Set ℂ) : Prop :=
  ∃ J : Finset (ℂ × ℝ), J.card ≤ n ∧ (∀ i ∈ J, i ∈ L) ∧ frontier A ⊆ walls J

theorem Drawn.combine (h : Drawn L n A) (k : Drawn L m B)
    (he : frontier E ⊆ frontier A ∪ frontier B) : Drawn L (n+m) E := by
  classical
  obtain ⟨I,hi,hi',hf⟩ := h
  obtain ⟨J,hj,hj',hg⟩ := k
  refine ⟨I ∪ J,(Finset.card_union_le ..).trans (Nat.add_le_add hi hj),
    fun i he => (Finset.mem_union.mp he).elim (hi' _) (hj' _),?_⟩
  intro z hz
  rcases (union_subset_union hf hg) (he hz) with h|h
  · obtain ⟨i,h₁,h₂⟩ := mem_iUnion₂.mp h
    exact mem_iUnion₂.mpr ⟨i,Finset.mem_union.mpr (.inl h₁),h₂⟩
  obtain ⟨i,h₁,h₂⟩ := mem_iUnion₂.mp h
  exact mem_iUnion₂.mpr ⟨i,Finset.mem_union.mpr (.inr h₁),h₂⟩

def Named (V : Set ℂ) (D : ι → Set ℂ) (L : Set (ℂ × ℝ)) (n : ℕ)
    (S : Finset (Finset ι)) : Prop :=
  ∃ A, Section.Mark V D S A ∧ Drawn L n A

def Layers (V : Set ℂ) (D : ι → Set ℂ) (L : Set (ℂ × ℝ)) (n : ℕ)
    (h : Strips (Finset ι)) : Prop :=
  ∀ k, Named V D L n (h.below k Finset.univ)

structure Lines (V : Set ℂ) (D : ι → Set ℂ) (L : Set (ℂ × ℝ)) (n : ℕ)
    (p : Grid (Finset ι)) : Prop where
  x : Layers V D L n p.x
  y : Layers V D L n p.y
  z : Layers V D L n p.z

namespace Named

theorem inter (u : Named V D L n S) (v : Named V D L m T) : Named V D L (n+m) (S ∩ T) := by
  obtain ⟨A,a,h₁⟩ := u
  obtain ⟨B,b,h₂⟩ := v
  exact ⟨_,a.inter b,h₁.combine h₂ ((frontier_inter_subset ..).trans
    (union_subset_union inter_subset_left inter_subset_right))⟩

theorem remove (u : Named V D L n S) (v : Named V D L m T) : Named V D L (n+m) (S \ T) := by
  obtain ⟨A,a,h₁⟩ := u
  obtain ⟨B,b,h₂⟩ := v
  refine ⟨_,a.sdiff b,h₁.combine h₂ ?_⟩
  rw [show A \ closure B = A ∩ (closure B)ᶜ from rfl]
  refine (frontier_inter_subset ..).trans (union_subset_union inter_subset_left ?_)
  rw [frontier_compl]
  exact inter_subset_right.trans frontier_closure_subset

theorem trim (u : Named V D L n S) : Named V D L n (S ∩ live V D) := by
  obtain ⟨A,a,h₁⟩ := u
  exact ⟨A,a.trim,h₁⟩

theorem more (u : Named V D L n S) (hn : n ≤ m) : Named V D L m S := by
  obtain ⟨A,a,I,hi,hh⟩ := u
  exact ⟨A,a,I,hi.trans hn,hh⟩

theorem below (u : Named V D L n S) (v : Layers V D L m h) (k : ℕ) :
    Named V D L (n+m) (h.below k S) := by
  have he : h.below k S = S ∩ h.below k Finset.univ := by
    ext i
    simp [Strips.below]
  rw [he]
  exact u.inter (v k)

theorem interval (u : Named V D L n S) (v : Layers V D L m h) (k l : ℕ) :
    Named V D L (n+2*m) (h.below l S \ h.below k Finset.univ) := by
  rw [two_mul,← Nat.add_assoc]
  exact (u.below v l).remove (v k)

theorem level (u : Named V D L n S) (v : Layers V D L m h) (k : ℕ) :
    Named V D L (n+2*m) (h.level k S) := by
  have he : h.level k S = h.below (k+1) S \ h.below k Finset.univ := by
    ext i
    simp only [Strips.below,Strips.level,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases hi : i ∈ S
    · simp only [hi,true_and]; omega
    simp [hi]
  rw [he]
  exact u.interval v _ _

theorem banded (u : Named V D L n S) (v : Layers V D L m h) (e : Slot) :
    Named V D L (n+2*m) (band h e S) := by
  rcases e with _|⟨k,_|_⟩
  · exact u.level v 0
  · exact u.level v k
  have he : h.two k S = h.below (k+2) S \ h.below k Finset.univ := by
    ext i
    simp only [Strips.below,Strips.two_filter,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases hi : i ∈ S
    · simp only [hi,true_and]; omega
    simp [hi]
  rw [band,he]
  exact u.interval v _ _

theorem window (u : Named V D L n S) (v : Lines V D L m p) (w : Window) :
    Named V D L (n+6*m) (keep p w S) := by
  rw [show n+6*m = n+2*m+2*m+2*m by omega]
  exact ((u.banded v.x _).banded v.y _).banded v.z _

theorem test (ho : IsOpen V) (he : Resolves V D E) (hv : Drawn L n V) (hd : Drawn L n E)
    (hS : S ∈ ({index V D E,(index V D E)ᶜ,∅,Finset.univ} : Finset (Finset (Finset ι)))) :
    Named V D L (2*n) S := by
  have hu : Named V D L n Finset.univ := ⟨_,Section.full ho D,hv⟩
  have hh : Named V D L n (index V D E) := ⟨_,Section.mark he,hd⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at hS
  rcases hS with rfl|rfl|rfl|rfl
  · exact hh.more (by omega)
  · rw [two_mul,Finset.compl_eq_univ_sdiff]
    exact hu.remove hh
  · exact ⟨∅,Section.empty _ _,∅,by simp,by simp,by simp⟩
  exact hu.more (by omega)

end Named
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence
