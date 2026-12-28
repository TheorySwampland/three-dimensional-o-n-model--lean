module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail.Block.Bend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail.Block.Gap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform bounds through the whole repeated word, including both
extensions. The quadratic path estimate restarts at each complete
period, so neither the height nor the coordinate displacement depends
on the number of repetitions. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail.Cycle

open UniqueCFT.Geometry.Pulse (Rails)
open UniqueCFT.Geometry.Pulse.Short UniqueCFT.Entropy UniqueCFT.Entropy.Pulse
open UniqueCFT.Entropy.PulseWord UniqueCFT.Entropy.PulseWord.Path

variable {h ε τ u : ℝ} {n k : ℕ} {b c : ℝ → ℝ}

/-- The position and height formulas are kept before and after
reindexing the rails by the physical diameter and total length. -/
def Coordinates {a L : ℝ} (i : Rails a L) (η m : ℝ) (b c : ℝ → ℝ) : Prop :=
  ∃ t : Tracks i η m, ∀ p : ℝ,
    t.top.coord p = p + b p ∧ t.bottom.coord p = p - b p ∧
    i.g (p + b p) = c p + b p ^ 2 ∧ i.k (p - b p) = a + c p - b p ^ 2

theorem Coordinates.reindex_pair {a L M η m : ℝ} (ha : a = 2) (hl : L = M)
    (i : Rails.GuardedPair a L) (hi : Coordinates i.val η m b c) :
    Coordinates (reindex ha hl i).val η m b c := by
  subst a M
  exact hi

theorem coordinates (s : Speed 1 h (ε / 4) (1 - margin ε)) (he : ε < 1 / 4)
    (hε : 0 < ε) (n k : ℕ) :
    Coordinates (blockPair s n k).val (margin ε) (ε * h / 4)
      (pathBend h (ε / 4) (1 - margin ε) (pulses (blocks n k)))
      (pathDrift h (ε / 4) (1 - margin ε) (pulses (blocks n k))) := by
  let p := pulses (blocks n k)
  have hw : Straight p := straight_pulses (pure_blocks n k)
  have hη : margin ε = 1 - 1 * |1 - margin ε| := by
    rw [one_mul, abs_of_nonneg (sub_nonneg.mpr (margin_bounds hε he).2), sub_sub_cancel]
  unfold blockPair pathPair
  apply Coordinates.reindex_pair
  apply Coordinates.reindex_pair
  rw [show ε * h / 4 = ε / 4 * h by ring]
  refine ⟨((UniqueCFT.Entropy.Pulse.Short.Packet.empty s hw).tracks hη), fun x => ?_⟩
  have ht : s.top p x = x + pathBend h (ε / 4) (1 - margin ε) p x := by
    rw [s.top_apply, one_mul]
  have hb : s.bottom p x = x - pathBend h (ε / 4) (1 - margin ε) p x := by
    rw [s.bottom_apply, one_mul]
  refine ⟨ht, hb, ?_, ?_⟩
  · simpa only [ht, one_mul] using! s.upperProfile_top p x
  · simpa only [hb, one_mul] using! s.lowerProfile_bottom p x

theorem displacement (s : Speed 1 h τ u) (hn : 0 < n) (hk : 0 < k) (x : ℝ) :
    |pathBend h τ u (pulses (blocks n k)) x| ≤ 4 * h * n ∧
    |pathDrift h τ u (pulses (blocks n k)) x| ≤ (4 * h * n) ^ 2 := by
  let w := pulses (blocks n k)
  let T := 4 * h * n
  have hh := s.step
  have hu : |u| ≤ 1 := by simpa only [one_mul] using s.subluminal.le
  have hf := mul_pos s.shoulder hh
  rcases le_total x 0 with hx | hx
  · obtain ⟨hb, hd⟩ := before u w hh s.shoulder s.short (hx.trans hf.le)
    change |pathBend h τ u w x| ≤ _ ∧ |pathDrift h τ u w x| ≤ _
    rw [hb, hd, abs_zero]
    exact ⟨by positivity, sq_nonneg _⟩
  rcases le_total x (T * k) with ht | ht
  · obtain ⟨j, hj, hj'⟩ := index hk (show x ∈ Set.Icc 0 (T * k) from ⟨hx, ht⟩)
    have h₀ : 0 ≤ x - start T j := sub_nonneg.mpr hj
    have h₁ : x - start T j ≤ T := by unfold finish at hj'; linarith only [hj']
    have h₂ := pathBend_sub_of_le u w hh s.shoulder s.short hj
    have h₃ := quadratic_error (hasDerivAt_pathDrift h τ u w)
      (fun p q => pathBend_sub_le u w p q hh s.shoulder s.short) (start T j) x
    have h₄ : pathBend h τ u w (start T j) = 0 ∧ pathDrift h τ u w (start T j) = 0 :=
      boundary s n j.isLt.le
    rw [h₄.1, sub_zero] at h₂
    rw [h₄.1, h₄.2, mul_zero, sub_zero, sub_zero] at h₃
    exact ⟨h₂.trans ((mul_le_of_le_one_left h₀ hu).trans h₁),
      h₃.trans ((mul_le_of_le_one_left (sq_nonneg _) hu).trans
        (pow_le_pow_left₀ h₀ h₁ 2))⟩
  have ht' : duration h w - τ * h ≤ x := by
    rw [show duration h w = T * k from (duration_word h _).trans (block_time h n k)]
    exact (sub_le_self _ hf.le).trans ht
  obtain ⟨hb, hd⟩ := after u w hh s.shoulder s.short ht'
  obtain ⟨j, hj⟩ := straight_pulses (pure_blocks n k)
  change |pathBend h τ u w x| ≤ _ ∧ |pathDrift h τ u w x| ≤ _
  rw [hb, hd]
  simp only [w, endBend, endDrift, coords, hj, horizontal, Int.cast_zero, zero_mul,
    mul_zero, add_zero, abs_zero]
  exact ⟨by positivity, sq_nonneg _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail.Cycle
