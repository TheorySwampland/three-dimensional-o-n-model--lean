module

public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Card

/-! Distances to the root are counted in long periods. A vacant bin
separates two batches. A run of occupied bins has length at most the
number of children and therefore needs no high-band estimate. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap

open Finset
open scoped Classical

variable {I : Type} {s : Finset I} {f : I → ℕ} {a b c M N : ℕ}

structure Span (f : I → ℕ) (M N a c : ℕ) (s : Finset I) : Prop where
  start : a ≤ M ∨ a = N
  stop : c ≤ M ∨ c = N
  mono : a ≤ c
  lower : ∀ i ∈ s, a ≤ f i
  upper : ∀ i ∈ s, f i + 2 ≤ c ∨ c = N

namespace Span

variable (h : Span f M N a c s)

include h

theorem cut (hb : b ≤ M) (ha : a ≤ b) (hc : b ≤ c) (hv : ∀ i ∈ s, f i + 1 ≠ b) :
    Span f M N a b (s.filter fun i => f i < b) ∧
    Span f M N b c (s.filter fun i => b ≤ f i) := by
  refine ⟨⟨h.start,.inl hb,ha,fun i hi => h.lower i (mem_filter.mp hi).1,?_⟩,
    ⟨.inl hb,h.stop,hc,fun _ hi => (mem_filter.mp hi).2,
      fun i hi => h.upper i (mem_filter.mp hi).1⟩⟩
  intro i hi
  obtain ⟨hi,hl⟩ := mem_filter.mp hi
  have := hv i hi
  exact Or.inl (by omega)

end Span

theorem vacant_or_short (f : I → ℕ) (s : Finset I) (lo hi : I) (hl : lo ∈ s)
    (hh : hi ∈ s) (h : f lo ≤ f hi) :
    f hi + 1 ≤ f lo + s.card ∨
      ∃ b, f lo + 2 ≤ b ∧ b ≤ f hi ∧ ∀ i ∈ s, f i + 1 ≠ b := by
  by_cases hs : Icc (f lo) (f hi) ⊆ s.image f
  · have hu := (card_le_card hs).trans card_image_le
    rw [Nat.card_Icc] at hu
    exact .inl (by omega)
  obtain ⟨n,hn,hv⟩ := not_subset.mp hs
  obtain ⟨h₀,h₁⟩ := mem_Icc.mp hn
  have he : ∀ i ∈ s, f i ≠ n := fun i hi h => hv (mem_image.mpr ⟨i,hi,h⟩)
  have := he lo hl
  have := he hi hh
  exact .inr ⟨n+1,by omega,by omega,fun i hi => by have := he i hi; omega⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap
