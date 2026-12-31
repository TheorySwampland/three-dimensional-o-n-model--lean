module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Divide

/-! Every split keeps track of sites outside the batch. A previously
attached child is strictly inside the starting scale. A later one is
outside the ending scale. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap

open Finset

variable {I : Type} {s t z R : Finset I} {f : I → ℕ} {a b c M N : ℕ}

theorem Span.union (hs : Span f M N a b s) (ht : Span f M N b c t)
    (he : ∀ i, i ∈ z ↔ i ∈ s ∨ i ∈ t) (hm : M ≤ N) : Span f M N a c z := by
  refine ⟨hs.start,ht.stop,hs.mono.trans ht.mono,?_,?_⟩
  · intro i hi
    exact ((he i).mp hi).elim (hs.lower i) (fun h => hs.mono.trans (ht.lower i h))
  intro i hi
  rcases (he i).mp hi with h|h
  · have := hs.upper i h
    have := ht.mono
    have := ht.stop
    omega
  exact ht.upper i h

theorem Divide.span (h : Divide f M N a c s) (hm : M ≤ N) : Span f M N a c s := by
  induction h with
  | @batch a l u c s hs hl hu hr =>
    exact (hl.union hu (z := s) (by simp) hm).union hr (by simp) hm
  | split he _ _ _ hs ht => exact hs.union ht he hm

structure Margin (f : I → ℕ) (N : ℕ) (R : Finset I) (a c : ℕ) (s : Finset I) : Prop where
  subset : s ⊆ R
  apart : ∀ i ∈ R, f i+2 ≤ a ∨ a = N ∨ i ∈ s ∨ c ≤ f i

namespace Margin

theorem full (f : I → ℕ) (R : Finset I) (N : ℕ) : Margin f N R 0 N R :=
  ⟨Subset.rfl,fun _ hi => .inr (.inr (.inl hi))⟩

theorem split (h : Margin f N R a c z) (hs : Span f M N a b s)
    (ht : Span f M N b c t) (he : ∀ i, i ∈ z ↔ i ∈ s ∨ i ∈ t) (hm : M ≤ N) :
    Margin f N R a b s ∧ Margin f N R b c t := by
  have := hs.mono
  have := ht.mono
  have := hs.stop
  constructor
  · refine ⟨fun i hi => h.subset ((he i).mpr (.inl hi)),fun i hi => ?_⟩
    rcases h.apart i hi with hx|hx|hx|hx
    · exact .inl hx
    · exact .inr (.inl hx)
    · exact .inr (.inr (((he i).mp hx).imp_right (ht.lower i)))
    omega
  refine ⟨fun i hi => h.subset ((he i).mpr (.inr hi)),fun i hi => ?_⟩
  rcases h.apart i hi with hx|hx|hx|hx
  · omega
  · omega
  · rcases (he i).mp hx with hg|hg
    · have := hs.upper i hg
      omega
    exact .inr (.inr (.inl hg))
  exact .inr (.inr (.inr hx))

end Margin
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap
