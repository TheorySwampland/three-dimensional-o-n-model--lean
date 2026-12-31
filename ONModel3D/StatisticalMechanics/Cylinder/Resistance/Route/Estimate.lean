module

public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Range
public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Route.Tail
import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Cost.Threshold
import Mathlib.Tactic

/-! Combine the logarithmic window with the direct tail. Both estimates
use the same diagonal threshold and hence the same representatives.
A fixed initial interval of integer levels costs only a constant. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Route

open Filter MeasureTheory
open Sign (Space period conduct)
open Resistance.Geometry (Sparse)

variable {N : ℕ+} {β : ℝ}

theorem of_short (hN : 2 ≤ N.val) (hβ : 0 < β) {r : ℕ} [NeZero r]
    {cap : ℕ+ → ℝ} {Z : ℝ} (hZ : 1 ≤ Z) {H : ℕ} (hH : 256 < H)
    (h : ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ᶠ L in Shape.widths, ∀ h : ℝ, 0 < h →
      h * Fintype.card (Space r L) ∈ Set.Icc (C * Real.log L.val) (cap L) →
      h ≤ 1 ∧ 1 ≤ h * Fintype.card (Space r L) ∧
      ∀ s : ℕ, (s:ℝ) ≤ 64 * Real.log L.val → ∀ i,
        (Ghost.law N β (period r L) h).real {σ | ¬ Sparse H
          (fun u => conduct β (period r L) h σ (i + period r L u) (i + period r L u))
          (Real.exp (-(Z*s)))} ≤ A * Real.exp (-(16*Z*s))) :
    Estimate N β r cap := by
  obtain ⟨C,A,hC,hA,h₁⟩ := h
  obtain ⟨B,hB,h₂⟩ := direct_tail hN hβ r hZ hH
  obtain ⟨K,hK,hk⟩ := Cost.threshold (N := N) hβ (by omega : 0 < H)
    (zero_lt_one.trans_le hZ) (add_pos hA hB)
  refine ⟨C,K,hC,hK,?_⟩
  filter_upwards [h₁,h₂] with L hshort hlong h hh hv
  obtain ⟨hu,hl,hs⟩ := hshort h hh hv
  refine hk (period r L) h hh hu (fun i s => ?_)
  rcases le_or_gt (s:ℝ) (64 * Real.log L.val) with he | he
  · exact (hs s he i).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hB.le) (Real.exp_pos _).le)
  exact (hlong h hh hu hl s he i).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left hA.le) (Real.exp_pos _).le)

theorem of_late (hN : 2 ≤ N.val) (hβ : 0 < β) {r : ℕ} [NeZero r]
    {cap : ℕ+ → ℝ} {Z : ℝ} (hZ : 1 ≤ Z) {H : ℕ} (hH : 256 < H)
    (h : ∃ s₀ : ℕ, ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ᶠ L in Shape.widths, ∀ h : ℝ, 0 < h →
      h * Fintype.card (Space r L) ∈ Set.Icc (C * Real.log L.val) (cap L) →
      h ≤ 1 ∧ 1 ≤ h * Fintype.card (Space r L) ∧
      ∀ s : ℕ, s₀ ≤ s → (s:ℝ) ≤ 64 * Real.log L.val → ∀ i,
        (Ghost.law N β (period r L) h).real {σ | ¬ Sparse H
          (fun u => conduct β (period r L) h σ (i + period r L u) (i + period r L u))
          (Real.exp (-(Z*s)))} ≤ A * Real.exp (-(16*Z*s))) :
    Estimate N β r cap := by
  obtain ⟨s₀,C,A,hC,hA,h₀⟩ := h
  refine of_short hN hβ hZ hH ⟨C,A + Real.exp (16*Z*s₀),hC,add_pos hA (Real.exp_pos _),?_⟩
  filter_upwards [h₀] with L hL h hh hv
  obtain ⟨hu,hl,hs⟩ := hL h hh hv
  refine ⟨hu,hl,fun s ht i => ?_⟩
  rcases le_total s₀ s with he | he
  · exact (hs s he ht i).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (Real.exp_pos _).le) (Real.exp_pos _).le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le)
    (Real.exp_pos _).le)
  rw [← Real.exp_add, ← sub_eq_add_neg]
  exact measureReal_le_one.trans (Real.one_le_exp (sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he) (by positivity))))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Route
