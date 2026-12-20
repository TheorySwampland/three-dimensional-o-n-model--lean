module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Gap
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyBoundary
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Cost of discarding the boundary strip in the tiled approximation of
os/vector/surface.md, lines 42–52, equation (3). -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open MeasureTheory Prism PhaseDiagram PhaseDiagram.Pressure
open PhaseDiagram.XY.Current (internalBonds internal_subset)

variable {N : ℕ+} {B : Finset Site} {β : ℝ}

private theorem abs_log_endWeight_le (β : ℝ) (x : Pattern N B) :
    |Real.log (endWeight N B β x)| ≤ 3 * |β| * B.card := by
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphereLaw N)
  let σ := fillRegion B (fun _ => s) x
  have hx : x = fun i : ↥B => σ i.val := by
    funext i
    simp only [σ, fillRegion, dite_eq_left i.property]
  have he : |energy N (internalBonds B) σ| ≤ 6 * (B.card : ℝ) := by
    refine (abs_energy_le _ _).trans ?_
    exact_mod_cast (Finset.card_le_card internal_subset).trans (XY.Current.Label.card_incident_le B)
  change |Real.log (Real.sqrt (weight β B 0 x))| ≤ _
  rw [Real.log_sqrt (show 0 ≤ weight β B 0 x from (Real.exp_pos _).le), hx]
  change |Real.log (freeWeight β B σ) / 2| ≤ _
  rw [freeWeight_eq_exp, Real.log_exp, abs_div, abs_mul, abs_of_pos (zero_lt_two : (0:ℝ) < 2)]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (abs_nonneg β))
    zero_le_two).trans_eq (by ring)

private theorem abs_log_transfer_le (hβ : 0 ≤ β) (x y : Pattern N B) :
    |Real.log ((spin N B hβ).T x y)| ≤ 12 * |β| * B.card := by
  have hk : |Real.log (kernel N B β x y)| ≤ |β| * B.card := by
    rw [abs_of_nonneg hβ, abs_le, Real.le_log_iff_exp_le (kernel_pos β x y),
      Real.log_le_iff_le_exp (kernel_pos β x y)]
    exact kernel_bounds hβ x y
  rw [spin_T, Real.log_mul (mul_pos (endWeight_pos _ _) (kernel_pos _ _ _)).ne'
    (endWeight_pos _ _).ne', Real.log_mul (endWeight_pos _ _).ne' (kernel_pos _ _ _).ne']
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add (abs_log_endWeight_le β x) hk))
    (abs_log_endWeight_le β y)).trans ?_)
  rw [show 3 * |β| * B.card + |β| * B.card + 3 * |β| * B.card =
    7 * |β| * B.card by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
    (Nat.cast_nonneg _)

private theorem abs_log_power_le (hβ : 0 ≤ β) (r : ℕ) (x y : Pattern N B) :
    |Real.log (power (spin N B hβ) r x y)| ≤ (r+1:ℝ) * (12 * |β| * B.card) := by
  induction r generalizing y with
  | zero => simpa only [power_zero, Nat.cast_zero, zero_add, one_mul] using
      abs_log_transfer_le hβ x y
  | succ r ih =>
    let F := (spin N B hβ).T y * power (spin N B hβ) r x
    have hf (z) : 0 < F z := mul_pos ((spin N B hβ).T_pos _ _) (power_pos _ _ _ _)
    have hb (z) : |Real.log (F z)| ≤ (r.succ+1:ℝ) * (12 * |β| * B.card) := by
      rw [show F z = (spin N B hβ).T y z * power (spin N B hβ) r x z from rfl,
        Real.log_mul ((spin N B hβ).T_pos _ _).ne' (power_pos _ _ _ _).ne']
      refine (abs_add_le _ _).trans ((add_le_add (abs_log_transfer_le hβ y z) (ih z)).trans_eq ?_)
      rw [Nat.cast_succ]
      ring
    have h := log_integral_cut (Finset.Subset.refl B) F 1 1 hf
      (fun _ => zero_lt_one) (fun _ => zero_lt_one)
      (fun z => by simpa only [ContinuousMap.one_apply, Real.log_one, add_zero, sub_zero] using hb z)
    rw [power_succ, Transfer.evolve_apply]
    simpa only [ContinuousMap.one_apply, integral_const, probReal_univ, one_smul, Real.log_one,
      add_zero, sub_zero, F, ContinuousMap.mul_apply, spin_ρ] using h

theorem abs_logPower_le (B : Finset Site) (hβ : 0 ≤ β) (r : ℕ) (σ τ : SpinConfiguration N) :
    |logPower B hβ r σ τ| ≤ (r+1:ℝ) * (12 * |β| * B.card) :=
  abs_log_power_le hβ r (fun i => σ i.val) (fun i => τ i.val)

theorem abs_middleLog_le (k : Fin 3) (B : Finset Site) (hβ : 0 ≤ β) (r : ℕ)
    (t : ℤ) (σ τ : SpinConfiguration N) :
    |middleLog k B hβ r t σ τ| ≤ 4 * tileCost β r * B.card := by
  rw [middleLog_eq]
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add (abs_logPower_le B hβ r _ _) (abs_logPower_le B hβ r _ _)))
    (abs_logPower_le B hβ (2*r+1) _ _)).trans_eq ?_)
  unfold tileCost
  push_cast
  ring

theorem abs_gap_le (k : Fin 3) (B : Finset Site) (hβ : 0 ≤ β) (r : ℕ)
    (t : ℤ) (σ τ : SpinConfiguration N) :
    |gap k B hβ r t σ τ| ≤ 8 * tileCost β r * B.card := by
  unfold gap
  exact (abs_sub _ _).trans ((add_le_add (abs_middleLog_le k B hβ r t σ σ)
    (abs_middleLog_le k B hβ r t σ τ)).trans_eq (by ring))

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
