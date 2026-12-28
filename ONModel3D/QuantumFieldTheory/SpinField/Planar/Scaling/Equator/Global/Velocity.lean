module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Observation
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Square integrability of each fixed magnetic observation, including
a smoothing allowance that may depend on the observation. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator

open Filter Set
open scoped Topology

open MeasureTheory Selection.Speed

variable {X : Type*} {K : Set X} {S : ℝ → X → X} {m : X → ℝ}
  {b G : ℝ → ℝ} {t₀ η β : ℝ}

/-- A derivative controlled by the exponential envelope and a
stretched exponential error has finite square integral on a tail.
No measurability of the original trajectory is required. -/
theorem Global.integrable_deriv_sq (h : Global K S m b t₀)
    (hη : 0 < η) (hβ : 0 < β) (hg : Bound (exponential b t₀ η) β G) :
    ∃ T, IntegrableOn (fun t => deriv G t ^ 2) (Ioi T) := by
  have he := h.envelope hη zero_lt_one
  obtain ⟨C, hC, hc⟩ := hg
  obtain ⟨D, hD, hd⟩ := he.compare
  have hm : Measurable (fun t => deriv G t ^ 2) := (measurable_deriv G).pow_const _
  apply integrable_of_window (s₀ := 0) (t₀ := 0) zero_lt_one hm.aemeasurable
    ((he.summable_cost_sq 0 zero_lt_one hβ).mul_left ((C * D) ^ 2))
  obtain ⟨T, hT⟩ := eventually_atTop.mp hc
  have ht := tendsto_time 0 zero_lt_one
  filter_upwards [ht.eventually hd, ht.eventually_ge_atTop T, ht.eventually_ge_atTop 0]
    with n hn hTn hn₀ t htn
  have herr := error_antitone hβ hn₀ (hn₀.trans htn.1.le) htn.1.le
  rw [Real.norm_eq_abs, abs_pow, ← mul_pow]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [mul_assoc, cost, mul_add]
  exact (hT t (hTn.trans htn.1.le)).2.trans (mul_le_mul_of_nonneg_left
    (add_le_add (hn t ⟨htn.1.le, htn.2⟩).2
      (herr.trans (le_mul_of_one_le_left (error_pos _ _).le hD))) hC)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator
