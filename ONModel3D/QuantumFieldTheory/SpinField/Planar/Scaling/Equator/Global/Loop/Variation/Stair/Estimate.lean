module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Stair.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Stair.Physical
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! At a nonnegative starting scale the torque is charged
on a single radial interval. The remaining dyadic error has a summable geometric majorant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Stair

open Real Set MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {M K A B c C : ℝ}

private theorem torque_sum (hs : StripEntropy S M) (ht : Torque S A)
    {q : ℤ} (hq : 0 ≤ q) (n : ℕ) :
    (∑ s ∈ Finset.range n, ∫ x in (2:ℝ)^(q+s)..2^(q+s+1),
      x * reading S (2^q) x) ≤ A := by
  have hi := intervalIntegral.sum_integral_adjacent_intervals
    (n := n) (a := fun j : ℕ => (2:ℝ)^(q+j))
    (fun _ _ => integrable_reading hs (2^q) _ _)
  simp only [Nat.cast_zero,add_zero,Nat.cast_succ,←add_assoc] at hi
  rw [hi]
  exact ht _ (one_le_zpow₀ one_le_two hq) _
    (zpow_le_zpow_right₀ one_le_two (le_add_of_nonneg_right (Int.natCast_nonneg _)))

theorem estimate_bound (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S) (hk : 0 ≤ K) (hh : Step.HalfBound S K)
    (hB : B ∈ Ioc 0 (1/16)) (hc : 1 ≤ c) (hC : 0 ≤ C) (ha : Clip S c C)
    (ht : Torque S A) : Bound S (dyadic B) := by
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt c (by norm_num : (1:ℝ) < 2)
  obtain ⟨D,_,hu⟩ := small hs hf he hk hh hB
  refine ⟨d,max D (A+2*C),fun q n => ?_⟩
  rcases lt_or_ge q 0 with hq | hq
  · exact le_max_of_le_left (hu d q hq n)
  refine le_max_of_le_right ((Finset.sum_le_sum (s := Finset.range n)
    (fun s _ => block_compare hs ha hc hC hB hd.le hq s)).trans ?_)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,mul_comm (2:ℝ) C]
  have hgeo : (∑ s ∈ Finset.range n, (1/2:ℝ)^s) ≤ 2 := sum_geometric_two_le n
  exact add_le_add (torque_sum hs ht hq n) (mul_le_mul_of_nonneg_left hgeo hC)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Stair
end
