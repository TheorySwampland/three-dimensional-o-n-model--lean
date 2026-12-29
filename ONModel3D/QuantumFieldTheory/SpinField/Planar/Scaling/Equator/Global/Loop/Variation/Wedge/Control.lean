module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Bootstrap.Weighted
import Mathlib.Tactic.Positivity

/-! The same logarithmic prior used to take the infinite-corner
limit makes the delayed envelope finite. A window estimate on just
one fixed corner then controls every arm and every half-disk radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge

open MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Reverse.Bootstrap

variable {S : Finset Sweep.Site → ℝ} {M K C : ℝ} {m : ℕ}

theorem Span.bounded (h : Span S (future (budget S)) m C) (hs : StripEntropy S M)
    (hf : Inner.FlipInvariant S) (he : ExteriorDecay S)
    (hk : 0 ≤ K) (hh : Step.HalfBound S K) (hC : 0 ≤ C)
    (hx : Absorbed S (future (budget S))) :
    ∃ D ≥ (0:ℝ), ∀ r > (0:ℝ), budget S r ≤ D := by
  obtain ⟨A,hA,ha⟩ := growth hs he hk hh
  have hw := FiniteWeight.of_log hA ha
  exact Reverse.Bootstrap.uniform hA ha (h.window hs hf he hk hh hC (fun _ hr => hw.le hr)
    (hw.mono (budget_mono hs he hk hh)) hx)

theorem Span.control (h : Span S (future (budget S)) m C) (hs : StripEntropy S M)
    (hf : Inner.FlipInvariant S) (he : ExteriorDecay S)
    (hk : 0 ≤ K) (hh : Step.HalfBound S K) (hC : 0 ≤ C)
    (hx : Absorbed S (future (budget S))) :
    (∃ D ≥ (0:ℝ), ∀ r > (0:ℝ), excess S r (8*r) ≤ D) ∧
    ∃ D ≥ (0:ℝ), ∀ r > (0:ℝ), r^2 * TwoSided.pressure S (Step.halfDisk r) 0 ≤ D := by
  obtain ⟨A,hA,ha⟩ := h.bounded hs hf he hk hh hC hx
  obtain ⟨B,hB,hb⟩ := hx 1 one_pos
  refine ⟨⟨B+1*A,by positivity,fun _ hr => (hb _ hr).trans ?_⟩,
    ⟨4*A,by positivity,fun _ hr => (budget_half hs he hk hh hr).trans
      (mul_le_mul_of_nonneg_left (ha _ hr) (by norm_num))⟩⟩
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (future_le hA ha hr) zero_le_one)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge
