module

public import ONModel3D.StatisticalMechanics.Cylinder.Cuts.Selection
import Mathlib.Tactic

/-! First choose a threshold with controlled count and mean jump, then
a noise realization with bounded coordinates and total jump. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cuts

open MeasureTheory High Displacement
open Stiffness.Cut.Random

variable {L b d : ℕ+} {r a z X : ℝ}
  {A B : Finset (Torus L b d)} {i j : Torus L b d}
  {ξ : Torus L b d → ℝ} {W : Finset (Torus L b d) → ℝ}

theorem select_height (A : Finset (Torus L b d)) (hW : Monotone W)
    (hX : 0 < X) (hWX : ∀ S, 0 ≤ W S ∧ W S ≤ X) (hr : 0 < r) (ha : 0 < a) :
    ∃ z ∈ Set.Ioc (a/4) (a/2),
      (a/4) * count A r z ≤ 24 * r^2 * Fintype.card (Torus L b d) ∧
      (a/4) * variation A W r z ≤ 64 * r * Real.exp 24 * X := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (a/4) (a/2))
  have hz : a/4 ≤ a/2 := by linarith
  have hμ : μ.real Set.univ = a/4 := by
    simp only [μ, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc, ENNReal.toReal_ofReal
      (sub_nonneg.mpr hz)]
    ring
  have hm : ∀ᵐ z ∂μ, z ∈ Set.Ioc (a/4) (a/2) := ae_restrict_mem measurableSet_Ioc
  obtain ⟨hi, ht⟩ := variation_bound A hW hWX hr hz
  obtain ⟨z, hz', hc, hv⟩ := select_both hm hμ (by positivity)
    (by positivity) (by positivity) (integrable_count A r _ _) hi
    (count_nonneg A r) (variation_nonneg A hW hr.le) (integral_count A r hz) ht
  exact ⟨z, hz', by linarith only [hc], by linarith only [hv]⟩

theorem select_point (A : Finset (Torus L b d)) (hW : Monotone W)
    (hX : 0 < X) (hWX : ∀ S, 0 ≤ W S ∧ W S ≤ X) (hr₀ : 1 ≤ r) (ha : 0 < a)
    (htrunc : 8 * (Fintype.card (Torus L b d) : ℝ) ≤ Real.exp (r / 2)) :
    ∃ z ∈ Set.Ioc (a/4) (a/2), ∃ ξ : Torus L b d → ℝ,
      (∀ i, |ξ i| ≤ r^2) ∧
      (a/4) * ((strip r (cut A z ξ)).card : ℝ) ≤ 24 * r^2 * Fintype.card (Torus L b d) ∧
      (a/4) * (∑ j, jump A W r z ξ j) ≤ 256 * r * Real.exp 24 * X := by
  have hr : 0 < r := zero_lt_one.trans_le hr₀
  obtain ⟨z, hz, hc, hv⟩ := select_height A hW hX hWX hr ha
  let g (ξ : Torus L b d → ℝ) := (a/4) * ∑ j, jump A W r z ξ j
  have hg : Integrable g (noise (fun _ => r)) :=
    (integrable_finsetSum _ fun j _ => integrable_jump A hWX hr z j).const_mul _
  have hn (ξ) : 0 ≤ g ξ :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => jump_nonneg hW hr.le j)
  have he : (∫ ξ, g ξ ∂noise (fun _ => r)) ≤ 64 * r * Real.exp 24 * X := by
    unfold g
    rw [integral_const_mul, integral_finsetSum _ fun j _ => integrable_jump A hWX hr z j]
    exact hv
  obtain ⟨ξ, hξ, ht⟩ := select_noise hr htrunc (by positivity) hg hn he
  refine ⟨z, hz, ξ, hξ, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left (strip_le hr₀ hξ) (by positivity)).trans hc
  · unfold g at ht
    linarith only [ht]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cuts
end
