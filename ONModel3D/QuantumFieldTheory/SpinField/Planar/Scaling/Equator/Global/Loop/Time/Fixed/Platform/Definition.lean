module

public import UniqueCFT.Entropy.Loop.Fillet.Work
import Mathlib.Tactic.Linarith

/-! # A moving graph with a stationary sloped ray -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Platform

open Filter MeasureTheory Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder Shoulder.Fillet TwoSided

structure Plateau (f : ℝ → ℝ → ℝ) (a b R d e k : ℝ) : Prop extends Path f a b where
  lower : ∀ t ∈ Icc a b, ∀ x, x ≤ 0 → 0 ≤ f t x
  slope : ∀ t ∈ Icc a b, ∀ x, 0 ≤ x → f t x = -x*k
  flat : ∀ t ∈ Icc a b, ∀ x, x ≤ -R → f t x = f t (-R)
  top : ∀ t ∈ Icc a b, ∀ x, f t x ≤ f t (-R)
  first : f a (-R) = d
  last : f b (-R) = e

namespace Plateau

variable {f : ℝ → ℝ → ℝ} {a b R d e k : ℝ} (h : Plateau f a b R d e k)

include h

theorem rise : d ≤ e := by
  rw [← h.first,← h.last]
  exact h.ends _

theorem initial (hR : 0 < R) : 0 ≤ d :=
  (h.lower _ (left_mem_Icc.mpr h.order) _ (neg_nonpos.mpr hR.le)).trans_eq h.first

theorem distant {x : ℝ} (hx : x ≤ -R) : f a x = d ∧ f b x = e :=
  ⟨(h.flat _ (left_mem_Icc.mpr h.order) _ hx).trans h.first,
    (h.flat _ (right_mem_Icc.mpr h.order) _ hx).trans h.last⟩

end Plateau

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Platform
end
