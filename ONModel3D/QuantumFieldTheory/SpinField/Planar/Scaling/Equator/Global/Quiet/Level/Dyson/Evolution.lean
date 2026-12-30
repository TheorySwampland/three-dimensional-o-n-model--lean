module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Dyson.Weight
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A Volterra equation in which each integration inserts a new first
letter. The exponential weight gives a bound independent of the initial
constant controlling the evolution. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Dyson

open Filter MeasureTheory Set
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

structure Evolution (c : ℝ) (w : Word → H) (F : ℝ → Word → H) : Prop where
  nonneg : 0 ≤ c
  start : ∀ l, Ordered l → ‖w l‖ ≤ price c l
  integrable : ∀ {r l}, Valid r l → IntegrableOn (fun t => F t ((t,())::l)) (Ioo 0 r)
  eq : ∀ {r l}, Valid r l → F r l = w l + ∫ t in Ioo 0 r, F t ((t,())::l)
  bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ {r l}, Valid r l → ‖F r l‖ ≤ B * weight c r l

namespace Evolution

variable {c r : ℝ} {l : Word} {w : Word → H} {F : ℝ → Word → H}

private theorem improve (h : Evolution c w F) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ {r l}, Valid r l → ‖F r l‖ ≤ K * weight c r l) (hr : Valid r l) :
    ‖F r l‖ ≤ (1 + K/2) * weight c r l := by
  rw [h.eq hr]
  refine (norm_add_le _ _).trans ?_
  rw [add_mul,one_mul]
  refine add_le_add ((h.start l hr.order).trans (price_le_weight h.nonneg hr.radius.1 _)) ?_
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae (h.integrable hr).norm
    ((weight_integrable c r l).const_mul K) ?_).trans ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hb (hr.cons ht)
  · rw [integral_const_mul,div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (integral_weight h.nonneg hr.radius.1 l) hK

theorem norm_le (h : Evolution c w F) (hr : Valid r l) : ‖F r l‖ ≤ 2 * weight c r l := by
  obtain ⟨B,hB,hb⟩ := h.bound
  have h₁ (n : ℕ) : ∀ {r l}, Valid r l → ‖F r l‖ ≤ (2 + B * (1/2)^n) * weight c r l := by
    induction n with
    | zero =>
      intro r l hv
      rw [pow_zero,mul_one]
      exact (hb hv).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num))
        (weight_nonneg h.nonneg _ _))
    | succ n ih =>
      intro r l hv
      refine (h.improve (K := 2 + B * (1/2)^n) (by positivity) ih hv).trans_eq ?_
      rw [pow_succ]
      ring
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hu := ((ht.const_mul B).const_add 2).mul_const (weight c r l)
  rw [mul_zero,add_zero] at hu
  exact ge_of_tendsto' hu fun n => h₁ n hr

end Evolution
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Dyson
