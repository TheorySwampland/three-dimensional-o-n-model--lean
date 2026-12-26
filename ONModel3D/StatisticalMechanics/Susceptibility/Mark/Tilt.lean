module

public import ONModel3D.StatisticalMechanics.Susceptibility.Mark.Ward
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! A perturbation of one free coordinate in a general real background.
The derivative of an odd reading is an ordinary product moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mark

open Filter LeeYang MvPolynomial
open FixedCenter.Large.Projection
open FixedCenter.Large.Sign (flip flip_hidden flip_other integral_flip)
open ExternalField.Decay (graphAction continuous_graphAction graphAction_flip)
open Stiffness.Slab (profile)
open scoped Topology

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E]
  {u v : E → V} {J : E → ℝ} {w : V → Fin N → ℝ} {j k : Fin N}

/-- Reflection in one free coordinate. -/
def reflect (k : Fin N) : (V → Spin N) → (V → Spin N) := flip k fun _ => -1

omit [Fintype V] in
theorem reflect_eq (k : Fin N) (σ : V → Spin N) (a : V) :
    (reflect k σ a).val k = -(σ a).val k := by
  simp [reflect, FixedCenter.Large.Sign.unit]

omit [Fintype V] in
theorem reflect_ne (hjk : j ≠ k) (σ : V → Spin N) (a : V) :
    (reflect k σ a).val j = (σ a).val j := flip_other _ _ _ hjk

theorem projection_reflect (k : Fin N) (g : V → ℝ) (σ : V → Spin N) :
    projection g k (reflect k σ) = -projection g k σ := by
  simp [projection, reflect_eq, Finset.sum_neg_distrib]

theorem projection_reflect_ne (hjk : j ≠ k) (g : V → ℝ) (σ : V → Spin N) :
    projection g j (reflect k σ) = projection g j σ := by
  simp only [projection, reflect_ne hjk]

theorem mean_reflect (hk : ∀ a, w a k = 0) (F : (V → Spin N) → ℝ) :
    mean (graphAction u v J w 0) (fun σ => F (reflect k σ)) =
      mean (graphAction u v J w 0) F := by
  have ht (σ : V → Spin N) : graphAction u v J w 0 (reflect k σ) = graphAction u v J w 0 σ := by
    rw [reflect, graphAction_flip hk (fun _ => rfl)]
    simp [FixedCenter.Large.Sign.unit]
  have h := integral_flip (a := k) (fun _ : V => -1) fun σ =>
    F σ * Real.exp (graphAction u v J w 0 σ)
  rw [mean, mean]
  refine congrArg (· / _) ?_
  simpa only [← show reflect k = flip k (fun _ : V => -1) from rfl, ht] using h

theorem expect_odd (hk : ∀ a, w a k = 0) {p : Poly V N}
    (hp : ∀ σ, ev p (reflect k σ) = -ev p σ) : expect u v J w p = 0 := by
  have h := mean_reflect (u := u) (v := v) (J := J) hk (ev p)
  simp only [hp, LayerBridge.Capacity.mean_neg] at h
  rw [expect_apply]
  linarith only [h]

/-- Add a field with strength t and profile g to the coordinate k. -/
def tilt (w : V → Fin N → ℝ) (k : Fin N) (g : V → ℝ) (t : ℝ) :=
  w + profile k (t • g)

omit [Fintype V] in
theorem tilt_zero (w : V → Fin N → ℝ) (k : Fin N) (g : V → ℝ) : tilt w k g 0 = w := by
  funext a c
  simp [tilt, profile]

omit [Fintype V] in
theorem tilt_other (hj : ∀ x, w x j = 0) (hjk : j ≠ k) (g : V → ℝ) (t : ℝ) (x : V) :
    tilt w k g t x j = 0 := by simp [tilt, profile, hj, hjk]

omit [Fintype V] in
theorem tilt_axis (hk : ∀ x, w x k = 0) (g : V → ℝ) (t : ℝ) (x : V) :
    tilt w k g t x k = (t • g) x := by simp [tilt, profile, hk]

theorem action_tilt (g : V → ℝ) (t : ℝ) :
    graphAction u v J (tilt w k g t) 0 =
      fun σ => graphAction u v J w 0 σ + t * projection g k σ := by
  funext σ
  simp [graphAction, tilt, profile, projection, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum, ite_mul, mul_assoc, add_assoc]

theorem deriv_tilt (g : V → ℝ) (p : Poly V N) :
    HasDerivAt (fun t => expect u v J (tilt w k g t) p)
      (expect u v J w (p * leg k g) - expect u v J w p * expect u v J w (leg k g)) 0 := by
  have hd := mean_deriv (continuous_graphAction u v J w 0) (continuous_ev p)
    (continuous_projection g k) 0
  simp only [expect_apply, action_tilt, funext (ev_mul p _), funext (ev_leg k g)]
  simpa only [zero_mul, add_zero, covariance] using hd

theorem tendsto_tilt (g : V → ℝ) (p : Poly V N) :
    Tendsto (fun t => expect u v J (tilt w k g t) p) (𝓝[>] 0) (𝓝 (expect u v J w p)) := by
  have hd := (deriv_tilt (u := u) (v := v) (J := J) (w := w) (k := k) g p).continuousAt
  rw [ContinuousAt, tilt_zero] at hd
  exact hd.mono_left nhdsWithin_le_nhds

theorem tendsto_odd (g : V → ℝ) {p : Poly V N} (hp : expect u v J w p = 0) :
    Tendsto (fun t => t⁻¹ * expect u v J (tilt w k g t) p) (𝓝[>] 0)
      (𝓝 (expect u v J w (p * leg k g))) := by
  have hd := (deriv_tilt (u := u) (v := v) (J := J) (w := w) (k := k) g p).tendsto_slope_zero_right
  simpa only [zero_add, smul_eq_mul, tilt_zero, hp, zero_mul, sub_zero] using hd

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mark
end
