module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Adjustment.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Adjustment.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The one-arm envelope is only integrated on a fixed time window.
This gives the finite displacement cost needed to remove the
additive correction from the moving angular table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Power

namespace Adjustment

def smear (J : ℝ → ℝ → ℝ) (p : ℝ) (φ : ℝ → ℝ) (w : ℝ × ℝ) :=
  ∫ s, term J p φ w.1 w.2 s

variable {p c x z D L : ℝ} {J : ℝ → ℝ → ℝ} {E φ : ℝ → ℝ}

private theorem trim (hs : ∀ s, L < |s| → φ s = 0) (t x u : ℝ)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    smear J p φ (t+u, x) =
      ∫ s in Icc (t - (L + 1)) (t + (L + 1)), term J p φ (t+u) x s := by
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero (fun s hh => ?_)).symm
  have he : L < |s - (t+u)| := by
    by_contra! hn
    exact hh ⟨by linarith only [(abs_le.mp hn).1, hu.1],
      by linarith only [(abs_le.mp hn).2, hu.2]⟩
  rw [term, hs _ he, zero_mul]

theorem cost (h : Adjustment J E z) (hp : 0 < p) (hc : 0 ≤ c) (he : WindowCost E)
    (ht : Time φ) (hL : 0 < L) (hs : ∀ s, L < |s| → φ s = 0)
    (hd : 0 ≤ D) (hb : ∀ s, |φ s| ≤ D) (hl : ∀ s r, |φ s - φ r| ≤ D * |s - r|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t x : ℝ, x ≤ z → ∀ᶠ u in 𝓝[>] (0 : ℝ),
      smear J p φ (path t x c u) - smear J p φ (t, x) ≤
        u * C * Real.exp x ^ (2 / 3 : ℝ) := by
  obtain ⟨A, ha, hi⟩ := he (L + 1) (add_pos hL zero_lt_one)
  let K := D * (p*c + 2)
  have hk : 0 ≤ K := mul_nonneg hd (add_nonneg (mul_nonneg hp.le hc) zero_le_two)
  refine ⟨K * A, mul_nonneg hk ha, fun t x hx => ?_⟩
  filter_upwards [h.test_step hp hc ht hd hb hl, Ioc_mem_nhdsGT zero_lt_one] with u hu hu'
  let I := Icc (t - (L + 1)) (t + (L + 1))
  have ht₀ := trim (J := J) (p := p) hs t x 0 ⟨le_rfl, zero_le_one⟩
  rw [add_zero] at ht₀
  have hr := sub_le_self x (mul_nonneg hc hu'.1.le)
  have hi₁ := h.integrable_term hp hx ht hd hb (hi t).1 t
  have hi₂ := h.integrable_term hp (hr.trans hx) ht hd hb (hi t).1 (t+u)
  let d := u * K * Real.exp x ^ (2 / 3 : ℝ)
  have hd' : 0 ≤ d := mul_nonneg (mul_nonneg hu'.1.le hk)
    (Real.rpow_nonneg (Real.exp_pos _).le _)
  have hm : (∫ s in I, term J p φ (t+u) (x-c*u) s - term J p φ t x s) ≤
      ∫ s in I, d * E s := integral_mono (hi₂.sub hi₁) ((hi t).1.const_mul d)
        (fun s => hu s t x hx)
  rw [path, trim hs t _ u ⟨hu'.1.le, hu'.2⟩, ht₀, ← integral_sub hi₂ hi₁]
  rw [integral_const_mul] at hm
  refine (hm.trans (mul_le_mul_of_nonneg_left (hi t).2 hd')).trans_eq ?_
  unfold d
  ring

end Adjustment

end Power

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
