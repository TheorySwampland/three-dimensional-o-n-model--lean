module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Derivative

/-! Uniform domination on a neighborhood of the self-dual point. Every
fixed derivative costs an arbitrarily small amount of radial decay. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing

open Real Filter Finset
open scoped Topology

/-- Local domination with an arbitrarily small exponential in the energy
of a single coordinate. The neighborhood may shrink with the rate. -/
def Growth (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ t in 𝓝 (0 : ℝ),
    ∀ X ≥ (0 : ℝ), |f t X| ≤ C * exp (ε * X)

namespace Growth

variable {f g : ℝ → ℝ → ℝ}

theorem add (hf : Growth f) (hg : Growth g) : Growth (fun t X => f t X + g t X) := by
  intro ε hε
  obtain ⟨A, hA, ha⟩ := hf ε hε
  obtain ⟨B, hB, hb⟩ := hg ε hε
  refine ⟨A + B, add_pos hA hB, ?_⟩
  filter_upwards [ha, hb] with t ht hu
  intro X hX
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (ht X hX) (hu X hX))

theorem mul (hf : Growth f) (hg : Growth g) : Growth (fun t X => f t X * g t X) := by
  intro ε hε
  obtain ⟨A, hA, ha⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨B, hB, hb⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨A * B, mul_pos hA hB, ?_⟩
  filter_upwards [ha, hb] with t ht hu
  intro X hX
  rw [abs_mul]
  refine (mul_le_mul (ht X hX) (hu X hX) (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm, ← exp_add, ← add_mul, add_halves]

theorem scalar {a : ℝ → ℝ} (ha : Continuous a) : Growth (fun t _ => a t) := by
  intro ε hε
  refine ⟨|a 0| + 1, by positivity, ?_⟩
  filter_upwards [ha.abs.continuousAt.eventually (gt_mem_nhds
    (show |a 0| < |a 0| + 1 by linarith))] with t ht
  intro X hX
  exact (le_of_lt ht).trans (le_mul_of_one_le_right (by positivity)
    (one_le_exp (mul_nonneg hε.le hX)))

theorem energy : Growth (fun _ X => X) := by
  intro ε hε
  refine ⟨ε⁻¹, inv_pos.mpr hε, Eventually.of_forall fun _ X hX => ?_⟩
  rw [abs_of_nonneg hX, le_inv_mul_iff₀ hε]
  exact (lt_add_one _).le.trans (add_one_le_exp _)

theorem sum (s : Finset ℕ) (f : ℕ → ℝ → ℝ → ℝ) (hf : ∀ j ∈ s, Growth (f j)) :
    Growth (fun t X => ∑ j ∈ s, f j t X) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact scalar continuous_const
  | @insert j s hj ih =>
    simp only [sum_insert hj]
    exact (hf _ (mem_insert_self _ _)).add (ih fun i hi => hf i (mem_insert_of_mem hi))

theorem leg_base (Δ : ℝ) : Growth (fun t X => leg Δ X t) := by
  intro ε hε
  have hp : Continuous phase := (phase_smooth 0).continuous
  have hq : Continuous (fun t : ℝ => -(2 * Δ * t)) := by fun_prop
  refine ⟨exp 1, exp_pos _, ?_⟩
  filter_upwards [hp.continuousAt.eventually (gt_mem_nhds (show phase 0 < ε by simpa)),
    hq.continuousAt.eventually (gt_mem_nhds (show -(2 * Δ * 0) < 1 by norm_num))] with t ht hu
  intro X hX
  change phase t < ε at ht
  change -(2 * Δ * t) < 1 at hu
  rw [leg, abs_of_pos (exp_pos _), ← exp_add, exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left ht.le hX]

/-- Control of arbitrary derivatives follows from the triangular
recurrence and smoothness of the normalized logarithmic slope. -/
theorem leg_order (Δ : ℝ) (n : ℕ) :
    Growth (fun t X => iteratedDeriv n (leg Δ X) t) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp only [iteratedDeriv_zero]; exact leg_base Δ
    | succ n =>
      simp_rw [leg_step]
      refine (mul (scalar continuous_const) (ih n (by omega))).add
        ((mul (scalar continuous_const) energy).mul (sum _ _ fun j _ => ?_))
      exact (scalar (continuous_const.mul ((speed_smooth j).continuous_iteratedDeriv' j))).mul
        (ih (n - j) (by omega))

end Growth

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing
