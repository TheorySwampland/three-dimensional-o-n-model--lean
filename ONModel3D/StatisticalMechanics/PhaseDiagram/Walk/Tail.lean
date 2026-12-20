module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Walk.Endpoint
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Walk.GaussianCost
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Walk.PowerTail
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Walk.ExpTail
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Positivity

/-! Integrate the pointwise decay and sum the return probabilities
starting at the 401st even moment, ising-ii/random.md, lines 143–148. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk

open MeasureTheory Real

theorem moment_decay {n : ℕ} (hn : 0 < n) :
    moment (2*n) ≤ 0.242 / ((n : ℝ) * √n) + exp (-(47 : ℝ) / 576 * n) := by
  let c := 47/144 * (n : ℝ)
  have hc : 0 < c := by unfold c; positivity
  have hi {f : ℝ → ℝ} (hf : Continuous f) : Integrable (gaussianCube c f) grid := by
    have hg : Continuous (gaussianCube c f) := by unfold gaussianCube; fun_prop
    exact hg.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi₁ := hi continuous_id
  have hi₂ := hi (continuous_const (y := π) |>.sub continuous_abs)
  have hs := (continuous_symbol.pow (2*n)).integrable_of_hasCompactSupport
    (μ := grid) (.of_compactSpace _)
  refine (integral_mono hs ((hi₁.add hi₂).add (integrable_const _))
    (fun p => symbol_decay p n)).trans ?_
  rw [integral_add' (hi₁.add hi₂) (integrable_const _), integral_add' hi₁ hi₂,
    integral_const, probReal_univ, one_smul]
  have h := add_le_add (integral_gaussianCube id (integral_gaussian_le hc))
    (integral_gaussianCube (fun x => π - |x|) (integral_gaussian_fold hc))
  rw [← two_mul] at h
  exact add_le_add (h.trans (gaussian_cost hn)) le_rfl

theorem moment_tail (m : ℕ) :
    (∑ n ∈ Finset.Ico 401 m, moment (2*n)) ≤ 0.024201 := by
  refine le_trans ?_ ((add_le_add (power_tail m) (exp_tail m)).trans_eq (by norm_num))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n hn => ?_
  have hp : 0 < n := lt_of_lt_of_le (by decide : 0 < 401) (Finset.mem_Ico.mp hn).1
  exact (moment_decay hp).trans (add_le_add le_rfl
    (le_mul_of_one_le_left (exp_pos _).le (by norm_num)))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk
