module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Stair.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Stair.Weight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The staircase sums use the physical radial moment at a single
base scale and its successive doublings. They control the sum of
all discarded corner tails along the shortening polygon edges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Stair

open MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder.Corner

def Bound (S : Finset Sweep.Site → ℝ) (b : ℕ → ℝ) : Prop :=
  ∃ (d : ℕ) (C : ℝ), ∀ (q : ℤ) (n : ℕ),
    ∑ s ∈ Finset.range n, band S b (2*s+d) (q+s) ≤ C

variable {S : Finset Sweep.Site → ℝ} {b : ℕ → ℝ} {M B D : ℝ}

theorem Bound.slant (h : Bound S b) (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hb : Potential.Aperture b B) (hB : B ≤ π/2) (hc : Potential.Power.Corner (Lo S) B D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (q : ℤ) (J : ℕ),
      ∑ j ∈ Finset.range (J+1), band S b j (q-j) ≤ K * (1 + log ((J:ℝ)+1)) := by
  obtain ⟨d, C, ht⟩ := h
  have hn : 0 ≤ C := by simpa only [Finset.range_zero, Finset.sum_empty] using ht 0 0
  exact weight (band S b) d (max C (D * log 2)) (le_max_of_le_left hn)
    (nonneg hs he) (fun j m => le_max_of_le_right (upper hs hb hc j m))
    (antitone hs hb hB) (fun q n => le_max_of_le_left (ht q n))

theorem Bound.tails (h : Bound S b) (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hb : Potential.Aperture b B) (hB : B ≤ π/2) (hc : Potential.Power.Corner (Lo S) B D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (r : ℝ), 0 < r → ∀ J : ℕ,
      ∑ j ∈ Finset.range (J+1), tail S (b j) (r / 2^j) ≤ K * (1 + log ((J:ℝ)+1)) := by
  obtain ⟨K, hK, hu⟩ := h.slant hs he hb hB hc
  exact ⟨4*K, by positivity, fun _ hr J =>
    (real_sum hs he hb hc J (fun q => hu q J) hr).trans_eq (mul_assoc _ _ _).symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Stair
end
