module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Quote.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost.Tower
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Weak.Result

/-! The raw spin tests in the price are exactly the two coefficients
of the pointwise rotation. The same coordinate bound gives a uniform
upper bound for the conductivity relative to the observation density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Quote

open MeasureTheory Finset Moderate Cost
open Chance (selected source)
open scoped ContDiff

variable {T : Type} [Fintype T] [DecidableEq T] {N : ℕ+} {a b c d : Fin N}
  {H : Space N T → ℝ} {h t κ : ℝ} {r : T → Bool}

omit [DecidableEq T] in
theorem raw_diag (H : Space N T → ℝ) (b c : Fin N) (h t : ℝ) (r : T → Bool)
    (i : selected r) :
    Price.mix (selected r) (Record.law H) (signal c)
      (Price.raw h t (diagTest b i) r) = coef H b c h t r i := by
  funext x
  unfold Price.mix coef Weak.A
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  dsimp only
  unfold Price.raw diagTest Weak.weighted signal Weak.axis
  rw [mul_sum, mul_sum]
  exact sum_congr rfl fun k _ => by ring

omit [DecidableEq T] in
theorem raw_pair (H : Space N T → ℝ) (b c d : Fin N) (h t : ℝ) (r : T → Bool)
    (i j : selected r) :
    Price.mix (selected r) (Record.law H) (signal c)
      (Price.raw h t (pairTest b d i j) r) = cross H b c d h t r i j := by
  funext x
  unfold Price.mix cross Weak.Hstar
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  dsimp only
  unfold Price.raw pairTest Weak.weighted signal Weak.axis
  rw [mul_sum, mul_sum, sum_mul, sum_mul]
  exact sum_congr rfl fun k _ => by ring

omit [DecidableEq T] in
theorem weighted_le (b : Fin N) (w : T → ℝ) (σ : Space N T) :
    |Weak.weighted Sum.inr b w σ| ≤ ∑ k, |w k| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (unit_signal b σ k)

omit [DecidableEq T] in
theorem coef_bound (hH : Continuous H) (b c : Fin N) (h t : ℝ) (r : T → Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, coef H b c h t r i x ≤ C * dens H c r x := by
  have := Record.law_probability hH
  let w := source h t r
  refine ⟨∑ k, |w k|, sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  intro i x
  have ha := (Weak.probe_amplitude (selected r) (Sum.inr : T → Vertex T) b c w i).cont x
  have hp := (Weak.probe_phi (selected r) (continuous_signal (T := T) c)).cont x
  unfold dens Noise.density
  rw [mul_comm, ← integral_mul_const]
  refine integral_mono (Record.integrable_continuous ha)
    ((Record.integrable_continuous hp).mul_const _) fun σ => ?_
  have hle : Weak.axis Sum.inr b σ i * Weak.weighted Sum.inr b w σ ≤ ∑ k, |w k| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (unit_signal b σ i)).trans (weighted_le b w σ)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hle (Noise.phi_nonneg _ _ _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Quote
end
