module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis.Conditional
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis.Phase
import Mathlib.Tactic.Positivity

/-! The integer-charge lower bound on the vertical edges controls the fourth
moment of the conditional mean velocity. Summing and averaging leaves a single
radial fourth harmonic under the initial field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis

open MeasureTheory LeeYang PhaseDiagram Real
open scoped unitInterval

namespace Model

variable {V E : Type} [Fintype V] [Fintype E] (G : Model V E) {t : ℝ}

/-- Half the negative conditional velocity of the first squared radius. -/
def drift (t : ℝ) (q : V → I) (i : V) : ℝ :=
  G.average t q (fun z => cross G.d (fill q z) i)

theorem drift_eq (t : ℝ) (q : V → I) (i : V) :
    G.drift t q i = amplitude G.d q i * XY.fourier G.character (G.strength t q) (rung i) := by
  simp only [drift, cross_fill G.hd.1, G.average_scale, G.average_character]

theorem drift_nonneg (ht : t ∈ Set.Icc 0 (π / 2)) (q : V → I) (i : V) :
    0 ≤ G.drift t q i := by
  rw [G.drift_eq]
  exact mul_nonneg (amplitude_nonneg _ _ _) (XY.fourier_nonneg _ (G.strength_nonneg ht q) _)

theorem average_harmonic (t : ℝ) (q : V → I) (i : V) :
    G.average t q (fun z => harmonic G.d (fill q z) i) =
      amplitude G.d q i ^ 2 * XY.fourier G.character (G.strength t q) (rung i ^ 2) := by
  simp only [harmonic_fill G.hd, G.average_scale, G.average_character]

theorem drift_fourth_le (ht : t ∈ Set.Icc 0 (π / 2)) (q : V → I) (i : V) :
    G.drift t q i ^ 4 ≤ G.average t q (fun z => harmonic G.d (fill q z) i) := by
  have hp : XY.fourier G.character (G.strength t q) (rung i) ^ 4 ≤
      XY.fourier G.character (G.strength t q) (rung i ^ 2) :=
    XY.fourier_power_le _ (G.strength_nonneg ht q) _ 2
  have hr : amplitude G.d q i ^ 4 ≤ amplitude G.d q i ^ 2 := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add]
    exact mul_le_of_le_one_right (sq_nonneg _) (amplitude_sq_le_one G.hd _ _)
  rw [G.average_harmonic, G.drift_eq, mul_pow]
  exact mul_le_mul hr hp (by positivity) (sq_nonneg _)

theorem drift_sum_le (ht : t ∈ Set.Icc 0 (π / 2)) (q : V → I) :
    ∑ i, G.drift t q i ^ 4 ≤ G.average t q (fun z => mixed G.d (fill q z)) := by
  have hc (i : V) : Continuous (fun z => harmonic G.d (fill q z) i) :=
    (continuous_apply i).comp ((continuous_harmonic _).comp (continuous_fill_at q))
  unfold mixed
  rw [G.average_sum _ _ hc]
  exact Finset.sum_le_sum fun i _ => G.drift_fourth_le ht q i

theorem mean_mixed_nonneg (ht : t ∈ Set.Icc 0 (π / 2)) :
    0 ≤ mean (G.action t) (mixed G.d) := by
  rw [← LayerBridge.Capacity.mean_const (G.continuous_action t) (0 : ℝ)]
  refine G.mean_mono_of_average t continuous_const (continuous_mixed _) fun q => ?_
  rw [G.average_const]
  exact (Finset.sum_nonneg fun i _ => pow_nonneg (G.drift_nonneg ht q i) 4).trans
    (G.drift_sum_le ht q)

theorem mean_radial_nonneg : 0 ≤ mean (G.action 0) (radial G.d) := by
  have h := G.mean_mixed_nonneg (t := π/4) ⟨by positivity, by linarith [pi_pos]⟩
  rw [G.mean_mixed_eq, cos_pi_div_four, sin_pi_div_four] at h
  exact nonneg_of_mul_nonneg_right h (by positivity)

theorem mean_mixed_le (t : ℝ) :
    mean (G.action t) (mixed G.d) ≤ (1 / 4) * mean (G.action 0) (radial G.d) := by
  rw [G.mean_mixed_eq]
  refine mul_le_mul_of_nonneg_right ?_ G.mean_radial_nonneg
  have h : (sin t ^ 2 + cos t ^ 2) ^ 2 = 1 := by rw [sin_sq_add_cos_sq, one_pow]
  linarith only [h, sq_nonneg (sin t ^ 2 - cos t ^ 2)]

end Model

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis
end
