module

public import ONModel3D.StatisticalMechanics.Cylinder.Cuts.Separation
import Mathlib.Tactic

/-! Integrating the size of the deterministic strip costs its width
times the number of sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cuts

open MeasureTheory High Displacement
open Stiffness.Cut.Random

variable {L b d : ℕ+} {r a z X : ℝ}
  {A B : Finset (Torus L b d)} {i j : Torus L b d}
  {ξ : Torus L b d → ℝ} {W : Finset (Torus L b d) → ℝ}

def count (A : Finset (Torus L b d)) (r z : ℝ) :=
  ((cut A (z - 3 * r ^ 2) 0).card : ℝ) - ((cut A (z + 3 * r ^ 2) 0).card : ℝ)

theorem plain_subset (A : Finset (Torus L b d)) (r z : ℝ) :
    cut A (z + 3 * r ^ 2) 0 ⊆ cut A (z - 3 * r ^ 2) 0 :=
  fun _ hx => mem_plain.mpr fun u hu => le_trans (by linarith only [sq_nonneg r]) (mem_plain.mp hx u hu)

theorem count_eq (A : Finset (Torus L b d)) (r z : ℝ) :
    count A r z =
      ((cut A (z - 3 * r ^ 2) 0 \ cut A (z + 3 * r ^ 2) 0).card : ℝ) := by
  rw [Finset.card_sdiff_of_subset (plain_subset A r z),
    Nat.cast_sub (Finset.card_le_card (plain_subset A r z))]
  rfl

theorem count_nonneg (A : Finset (Torus L b d)) (r z : ℝ) : 0 ≤ count A r z := by
  rw [count_eq]
  exact Nat.cast_nonneg _

theorem strip_le (hr : 1 ≤ r) (hξ : ∀ i, |ξ i| ≤ r ^ 2) :
    ((strip r (cut A z ξ)).card : ℝ) ≤ count A r z := by
  rw [count_eq]
  exact Nat.cast_le.mpr (Finset.card_le_card (strip_subset hr hξ))

theorem measurable_plain (A : Finset (Torus L b d)) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun z => ((cut A (f z) 0).card : ℝ)) := by
  have h : Antitone (fun z => ((cut A z 0).card : ℝ)) := by
    intro x y hxy
    refine Nat.cast_le.mpr (Finset.card_le_card ?_)
    exact fun i hi => mem_plain.mpr fun u hu => hxy.trans (mem_plain.mp hi u hu)
  exact h.measurable.comp hf

theorem integrable_count (A : Finset (Torus L b d)) (r z₀ z₁ : ℝ) :
    IntegrableOn (count A r) (Set.Ioc z₀ z₁) := by
  refine integrable_of_bounded
    ((measurable_plain A (measurable_id.sub_const (3 * r ^ 2))).sub
      (measurable_plain A (measurable_id.add_const (3 * r ^ 2))))
    (B := (Fintype.card (Torus L b d) : ℝ)) fun z => ?_
  rw [abs_of_nonneg (count_nonneg A r z), count_eq]
  exact Nat.cast_le.mpr (Finset.card_le_univ _)

theorem integral_count (A : Finset (Torus L b d)) (r : ℝ) {z₀ z₁ : ℝ} (hz : z₀ ≤ z₁) :
    (∫ z in Set.Ioc z₀ z₁, count A r z) ≤ 6 * r ^ 2 * Fintype.card (Torus L b d) := by
  let F (z : ℝ) := ((cut A (z + 3 * r ^ 2) 0).card : ℝ)
  have hm : Measurable F := measurable_plain A (measurable_id.add_const _)
  have h0 (z : ℝ) : 0 ≤ F z := Nat.cast_nonneg _
  have h1 (z : ℝ) : F z ≤ 0 + Fintype.card (Torus L b d) := by
    rw [zero_add]
    exact Nat.cast_le.mpr (Finset.card_le_univ _)
  have he : count A r = fun z => F (z - 6 * r ^ 2) - F z := by
    funext z
    unfold count F
    rw [show z - 6 * r ^ 2 + 3 * r ^ 2 = z - 3 * r ^ 2 by ring]
  rw [← intervalIntegral.integral_of_le hz, he]
  exact integral_lower_le hm h0 h1 (by positivity) z₀ z₁

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cuts
end
