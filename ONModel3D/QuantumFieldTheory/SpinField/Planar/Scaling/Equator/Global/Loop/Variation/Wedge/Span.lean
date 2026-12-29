module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge.Run
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A bound across one radial window may have a fixed multiple of
the two physical endpoint tails. Only terms paid on every shell
must have a small coefficient of the global budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge

open MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

def Span (S : Finset Sweep.Site → ℝ) (w : ℝ → ℝ) (m : ℕ) (C : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ D ≥ (0:ℝ), ∀ r > (0:ℝ), ∀ n : ℕ,
    radial S (r/30) (r*2^n/30) angle ≤ ((n:ℝ)+1) * (D + ε * w (r*2^n)) +
      C * (price S (r/2^m) + price S (r*2^n/2^m))

variable {S : Finset Sweep.Site → ℝ} {M K C : ℝ} {m : ℕ} {w : ℝ → ℝ}

theorem Span.partial (h : Span S w m C) (hs : StripEntropy S M)
    (hf : Inner.FlipInvariant S) (he : ExteriorDecay S)
    (hk : 0 ≤ K) (hh : Step.HalfBound S K) (hC : 0 ≤ C)
    (hw : ∀ r > (0:ℝ), 0 ≤ w r) (hm : MonotoneOn w (Ioi 0))
    (hx : ∀ ε > (0:ℝ), ∃ D ≥ (0:ℝ), ∀ r > (0:ℝ), excess S r (8*r) ≤ D + ε*w r) :
    ∀ ε > (0:ℝ), ∃ D ≥ (0:ℝ), ∀ r > (0:ℝ), ∀ n : ℕ,
      run S r n ≤ ((n:ℝ)+1) * (D + ε * w (r*2^n)) + (3+40000*C) *
        (price S (r/2^m) + price S (r*2^n/2^m) + price S (r*2^n)) := by
  intro ε hε
  obtain ⟨A,hA,ha⟩ := hx (ε/40600) (by positivity)
  obtain ⟨B,hB,hb⟩ := h (ε/40600) (by positivity)
  have hM := (abs_nonneg _).trans (hs.site 0 ∅)
  refine ⟨400*M+600*A+40000*B,by positivity,fun r hr n => ?_⟩
  have hu : 0 < r * 2^n := by positivity
  have hi := run_price hs hf he hk hh hr n (B := A + ε/40600*w (r*2^n))
    (fun x hx => (ha x hx.1).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hm hx.1 hu hx.2) (by positivity))))
  linarith only [hi,hb r hr n,hM,hA, mul_nonneg hε.le (hw _ hu),
    price_nonneg hs he (show 0 < r/2^m by positivity),
    price_nonneg hs he (show 0 < r*2^n/2^m by positivity),
    mul_nonneg hC (price_nonneg hs he hu)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge
end
