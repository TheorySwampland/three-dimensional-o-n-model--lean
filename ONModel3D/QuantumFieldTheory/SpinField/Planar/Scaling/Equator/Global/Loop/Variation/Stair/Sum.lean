module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Stair.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Sum the tail recursion over a finite family of corners before
taking a supremum in the spatial index. This avoids replacing the
individual ray tails by their uniform bound at every turn. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Stair

open MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder.Corner

variable {S : Finset Sweep.Site → ℝ} {b : ℕ → ℝ} {M B D K : ℝ}

theorem tail_sum (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hb : Potential.Aperture b B) (hc : Potential.Power.Corner (Lo S) B D)
    (J : ℕ) (h : ∀ q : ℤ, ∑ j ∈ Finset.range (J+1), band S b j (q-j) ≤ K)
    (q : ℤ) :
    ∑ j ∈ Finset.range (J+1), tail S (b j) (2^(q-j)) ≤ 2*K := by
  let F (m : ℤ) := ∑ j ∈ Finset.range (J+1), tail S (b j) (2^(m-j))
  have hbd : BddAbove (range F) := by
    refine ⟨∑ _j ∈ Finset.range (J+1), D, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact Finset.sum_le_sum fun j _ => (estimate hc (hb.valid j) (by positivity)).2
  have hu (m : ℤ) : F m ≤ sSup (range F) := le_csSup hbd (mem_range_self m)
  have hv : sSup (range F) ≤ K + sSup (range F) / 2 := by
    apply csSup_le (range_nonempty F)
    rintro _ ⟨m, rfl⟩
    have ht := Finset.sum_le_sum (s := Finset.range (J+1))
      (fun j _ => split hs he hb hc j (m-j))
    simp only [show ∀ j : ℕ, m-(j:ℤ)+1 = m+1-j from fun j => by omega,
      Finset.sum_add_distrib, ← Finset.sum_div] at ht
    exact ht.trans (add_le_add (h m) (div_le_div_of_nonneg_right (hu (m+1)) zero_le_two))
  exact (hu q).trans (by linarith only [hv])

theorem real_sum (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hb : Potential.Aperture b B) (hc : Potential.Power.Corner (Lo S) B D)
    (J : ℕ) (h : ∀ q : ℤ, ∑ j ∈ Finset.range (J+1), band S b j (q-j) ≤ K)
    {r : ℝ} (hr : 0 < r) :
    ∑ j ∈ Finset.range (J+1), tail S (b j) (r / 2^j) ≤ 4*K := by
  obtain ⟨q, hq, hu⟩ := exists_mem_Ico_zpow hr one_lt_two
  have hh := mul_le_mul_of_nonneg_left (tail_sum hs he hb hc J h q) zero_le_two
  rw [Finset.mul_sum, show 2 * (2*K) = 4*K by ring] at hh
  refine le_trans (Finset.sum_le_sum fun j _ => compare hs he hc (hb.valid j) (by positivity) ?_) hh
  rw [zpow_sub₀ two_ne_zero, zpow_natCast, ← mul_div_assoc]
  rw [double] at hu
  exact ⟨div_le_div_of_nonneg_right hq (by positivity), div_lt_div_of_pos_right hu (by positivity)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Stair
