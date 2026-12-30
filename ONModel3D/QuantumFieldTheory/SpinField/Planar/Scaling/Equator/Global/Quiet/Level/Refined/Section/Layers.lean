module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Section.Support
import Mathlib.Tactic.Linarith

/-! Taking an individual level, or two consecutive levels, adds
at most two circular supports. Within a grid window this argument
needs to be repeated just three times. -/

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

variable {p q : Grid (Finset ι)} {h : Strips (Finset ι)} {k : ℕ}

def Named (V : Set ℂ) (D : ι → Set ℂ) (E : Set ℂ) (a b : ℝ) (n : ℕ)
    (S : Finset (Finset ι)) : Prop :=
  ∃ A, Mark V D S A ∧ Support V E a b n A

def Layers (V : Set ℂ) (D : ι → Set ℂ) (E : Set ℂ) (a b : ℝ) (h : Strips (Finset ι)) : Prop :=
  ∀ k : ℕ, Named V D E a b 1 (h.below k Finset.univ)

structure Lines (V : Set ℂ) (D : ι → Set ℂ) (E : Set ℂ) (a b : ℝ) (p : Grid (Finset ι)) : Prop where
  x : Layers V D E a b p.x
  y : Layers V D E a b p.y
  z : Layers V D E a b p.z

namespace Named

theorem inter (u : Named V D E a b n S) (v : Named V D E a b m T) :
    Named V D E a b (n+m) (S ∩ T) := by
  obtain ⟨A,ha,ha'⟩ := u
  obtain ⟨B,hb,hb'⟩ := v
  exact ⟨_,ha.inter hb,ha'.inter hb'⟩

theorem sdiff (u : Named V D E a b n S) (v : Named V D E a b m T) :
    Named V D E a b (n+m) (S \ T) := by
  obtain ⟨A,ha,ha'⟩ := u
  obtain ⟨B,hb,hb'⟩ := v
  exact ⟨_,ha.sdiff hb,ha'.sdiff hb'⟩

theorem trim (u : Named V D E a b n S) : Named V D E a b n (S ∩ live V D) := by
  obtain ⟨A,ha,ha'⟩ := u
  exact ⟨_,ha.trim,ha'⟩

theorem more (u : Named V D E a b n S) (hn : n ≤ m) : Named V D E a b m S := by
  obtain ⟨A,ha,ha'⟩ := u
  exact ⟨_,ha,ha'.more hn⟩

theorem below (u : Named V D E a b n S) (v : Layers V D E a b h) (k : ℕ) :
    Named V D E a b (n+1) (h.below k S) := by
  have he : h.below k S = S ∩ h.below k Finset.univ := by
    ext i
    simp [Strips.below]
  rw [he]
  exact u.inter (v k)

theorem level (u : Named V D E a b n S) (v : Layers V D E a b h) (k : ℕ) :
    Named V D E a b (n+2) (h.level k S) := by
  have he : h.level k S = h.below (k+1) S \ h.below k Finset.univ := by
    ext i
    simp only [Strips.below,Strips.level,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases hi : i ∈ S
    · simp only [hi,true_and]
      omega
    simp [hi]
  rw [he]
  exact (u.below v _).sdiff (v k)

theorem banded (u : Named V D E a b n S) (v : Layers V D E a b h) (e : Slot) :
    Named V D E a b (n+2) (band h e S) := by
  rcases e with _|⟨k,_|_⟩
  · exact u.level v 0
  · exact u.level v k
  have he : h.two k S = h.below (k+2) S \ h.below k Finset.univ := by
    ext i
    simp only [Strips.below,Strips.two_filter,Finset.mem_sdiff,Finset.mem_filter,
      Finset.mem_univ,true_and]
    by_cases hi : i ∈ S
    · simp only [hi,true_and]
      omega
    simp [hi]
  rw [band,he]
  exact (u.below v _).sdiff (v k)

theorem window (u : Named V D E a b n S) (v : Lines V D E a b p) (w : Window) :
    Named V D E a b (n+6) (keep p w S) :=
  ((u.banded v.x _).banded v.y _).banded v.z _

theorem test (ho : IsOpen V) (h : Resolves V D E)
    (hS : S ∈ ({index V D E,(index V D E)ᶜ,∅,Finset.univ} : Finset (Finset (Finset ι)))) :
    Named V D E a b 0 S := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hS
  rcases hS with rfl|rfl|rfl|rfl
  · exact ⟨_,mark h,Support.raw subset_union_right⟩
  · exact ⟨_,(mark h).complement ho,
      (Support.raw (a := a) (b := b) (A := V) subset_union_left).sdiff
        (Support.raw subset_union_right)⟩
  · exact ⟨_,empty _ _,Support.raw (by simp)⟩
  exact ⟨_,full ho _,Support.raw subset_union_left⟩

end Named

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Section
