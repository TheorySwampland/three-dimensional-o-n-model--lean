module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Label.Primitive
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A positive correction at a smaller angle is bounded by rescaling
the same integral at the larger angle. Finite displacements avoid
any differentiability assumption on the raw corner correction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Power

/-- Nonnegative corner correction at physical time s and angle b.
The envelope E can absorb the fixed constants and the contributions
of both labels. -/
structure Adjustment (J : ℝ → ℝ → ℝ) (E : ℝ → ℝ) (z : ℝ) : Prop where
  measurable : Measurable (Function.uncurry J)
  nonnegative : ∀ s, 0 ≤ E s
  bound : ∀ s, ∀ b ∈ Ioc 0 (Real.exp z), J s b ∈ Icc 0 (b ^ (2 / 3 : ℝ) * E s)

variable {p c x y z : ℝ} {J : ℝ → ℝ → ℝ} {E : ℝ → ℝ}

namespace Adjustment

theorem fixed (h : Adjustment J E z) (hp : 0 < p) (hx : x ≤ z) (s : ℝ) :
    Integrable (fun u => J s (Real.exp x * u)) (law p) ∧
    read p (J s) x ∈ Icc 0 (Real.exp x ^ (2 / 3 : ℝ) * E s) := by
  let _ := probability hp
  let f u := J s (Real.exp x * u)
  let K := Real.exp x ^ (2 / 3 : ℝ) * E s
  have hm : Measurable f :=
    h.measurable.comp (show Measurable (fun u : ℝ => (s, Real.exp x * u)) from
      measurable_const.prodMk (measurable_const.mul measurable_id))
  have hh : ∀ᵐ u ∂law p, f u ∈ Icc 0 K := by
    filter_upwards [support p] with u hu
    have hl := mul_pos (Real.exp_pos x) hu.1
    have he := mul_le_of_le_one_right (Real.exp_pos x).le hu.2
    have hd := h.bound s _ ⟨hl, he.trans (Real.exp_le_exp.mpr hx)⟩
    exact ⟨hd.1, hd.2.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hl.le he (by norm_num)) (h.nonnegative _))⟩
  have hi := Integrable.of_bound (μ := law p) hm.aestronglyMeasurable K
    (hh.mono fun _ hu => by rw [Real.norm_of_nonneg hu.1]; exact hu.2)
  have he := integral_mono_ae hi (integrable_const K) (hh.mono fun _ hu => hu.2)
  rw [integral_const, probReal_univ, one_smul] at he
  exact ⟨hi, integral_nonneg_of_ae (hh.mono fun _ hu => hu.1), he⟩

theorem rescale (h : Adjustment J E z) (hp : 0 < p) (hx : x ≤ z) (hy : y ≤ x) (s : ℝ) :
    read p (J s) y ≤ Real.exp (p * (x - y)) * read p (J s) x := by
  have hi := weighted_integrable hp (J s) x (h.fixed hp hx s).1
  have hn : ∀ᵐ u ∂volume.restrict (Ioc 0 (Real.exp x)), 0 ≤ weighted p (J s) u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have h₁ := h.bound s _ ⟨hu.1, hu.2.trans (Real.exp_le_exp.mpr hx)⟩
    exact mul_nonneg (mul_nonneg hp.le (Real.rpow_nonneg hu.1.le _)) h₁.1
  have hh := intervalIntegral.integral_mono_interval le_rfl (Real.exp_pos y).le
    (Real.exp_le_exp.mpr hy) hn hi
  rw [primitive hp, primitive hp] at hh
  apply le_of_mul_le_mul_left _ (Real.exp_pos (p*y))
  rw [← mul_assoc, ← Real.exp_add, show p * y + p * (x-y) = p * x by ring]
  exact hh

private theorem rate (p c : ℝ) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), Real.exp (p * c * u) - 1 ≤ u * (p*c + 1) := by
  have hf := ((hasDerivAt_id' (0 : ℝ)).const_mul (p * c)).exp
  have hs := hf.tendsto_slope_zero_right
  simp only [zero_add, mul_zero, Real.exp_zero, mul_one, one_mul, smul_eq_mul] at hs
  filter_upwards [hs.eventually_le_const (lt_add_one _), self_mem_nhdsWithin] with u hu hp
  rw [← div_eq_inv_mul, div_le_iff₀' (show 0 < u from hp)] at hu
  exact hu

theorem step (h : Adjustment J E z) (hp : 0 < p) (hc : 0 ≤ c) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ s x : ℝ, x ≤ z →
      read p (J s) (x - c * u) - read p (J s) x ≤
        u * (p*c + 1) * (Real.exp x ^ (2 / 3 : ℝ) * E s) := by
  filter_upwards [rate p c, self_mem_nhdsWithin] with u hu hu' s x hx
  have hv : 0 < u := hu'
  have hh := h.rescale hp hx (sub_le_self x (mul_nonneg hc hv.le)) s
  rw [sub_sub_cancel, ← mul_assoc] at hh
  have ha := (h.fixed hp hx s).2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha.2
    (mul_nonneg hv.le (add_nonneg (mul_nonneg hp.le hc) zero_le_one)))
  linarith only [hh, mul_le_mul_of_nonneg_right hu ha.1]

end Adjustment

end Power

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
