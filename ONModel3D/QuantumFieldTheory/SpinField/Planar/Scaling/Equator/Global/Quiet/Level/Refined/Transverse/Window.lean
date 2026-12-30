module

public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Union

/-! A circle crossing a region along finitely many smooth boundary
arcs. The same finite set of points covers the boundary in an entire
annular neighborhood, with a radius proportional to the distance
from the central circle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Transverse

open Set Metric
open scoped Topology ComplexConjugate

variable {N S T : Set ℂ} {p q c x y z u v : ℂ} {r s t d ρ ε C : ℝ}

def Patch (N : Set ℂ) (z : ℂ) : Prop :=
  ∃ p : ℂ, ∃ r : ℝ, 0 < r ∧ dist z p = r ∧ ∃ ε : ℝ, 0 < ε ∧
    (N ∩ ball z ε = ball p r ∩ ball z ε ∨
      N ∩ ball z ε = (closedBall p r)ᶜ ∩ ball z ε)

structure Crossing (N : Set ℂ) (c : ℂ) (d : ℝ) where
  radius : ℝ
  mid : radius ∈ Ioo (d/2) (3*d/4)
  margin : ℝ
  thin : margin ∈ Ioo 0 (d/8)
  C : ℝ
  pos : 0 < C
  points : Finset ℂ
  on : ∀ z ∈ points, dist z c = radius
  near : ∀ x ∈ frontier N, |dist x c - radius| < margin →
    ∃ z ∈ points, dist x z ≤ C * |dist x c - radius|
  patch : ∀ z ∈ points, Patch N z

def Circles (S : Set ℂ) : Prop :=
  ∃ K : Finset (ℂ × ℝ), (∀ i ∈ K, 0 < i.2) ∧ S ⊆ ⋃ i ∈ K, sphere i.1 i.2

theorem Circles.mono (h : Circles S) (ht : T ⊆ S) : Circles T := by
  obtain ⟨K,hk,hs⟩ := h
  exact ⟨K,hk,ht.trans hs⟩

theorem Circles.empty : Circles ∅ := ⟨∅,by simp,empty_subset _⟩

theorem Circles.sphere (p : ℂ) (hr : 0 < r) : Circles (sphere p r) := by
  refine ⟨{(p,r)},?_,?_⟩
  · simpa using hr
  · simp

theorem Circles.union (h : Circles S) (k : Circles T) : Circles (S ∪ T) := by
  classical
  obtain ⟨I,hi,hs⟩ := h
  obtain ⟨J,hj,ht⟩ := k
  refine ⟨I ∪ J,fun i he => (Finset.mem_union.mp he).elim (hi i) (hj i),?_⟩
  rintro z (hz|hz)
  · obtain ⟨i,h₁,h₂⟩ := mem_iUnion₂.mp (hs hz)
    exact mem_iUnion₂.mpr ⟨i,Finset.mem_union_left _ h₁,h₂⟩
  obtain ⟨i,h₁,h₂⟩ := mem_iUnion₂.mp (ht hz)
  exact mem_iUnion₂.mpr ⟨i,Finset.mem_union_right _ h₁,h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Transverse
